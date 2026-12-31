module

public import OAI.NumberTheory.Langlands.CohomPalette
public import OAI.NumberTheory.Langlands.Hyper.StageFree

/-!
# Maps of ring coefficients on fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Hyper
variable {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {σ τ υ : ℂ →+* ℂ} {A B R : Arena}
  {L L' L'' : Type} [AddCommGroup L] [Module ℂ L]
  [AddCommGroup L'] [Module ℂ L'] [AddCommGroup L''] [Module ℂ L'']
  {T : Trial ℂ C L} {U : Trial ℂ D L'} {W : Trial ℂ E L''}
  {P : Palette A L} {Q : Palette B L'} {S : Palette R L''} {X : C} {Y : D} {Z : E}

namespace Arena.SHom

lemma isMap (f : SHom σ A B) : A.signed.dga.IsMap B.signed.dga f.L.toLinearMap where
  degree := .of_pres fun _ _ => f.homog
  one := map_one f
  mul := map_mul f
  comm _ := (map_zero f).symm

variable [RingHomIsometric σ] (f : SHom σ A B)

lemma inv (z) : σ (σ z) = z := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous σ.isometry.continuous with h | h <;>
    simp [h]

def arg : B.Tests →ₛₗ[σ] A.Tests where
  toFun φ :=
    { toFun := fun x => σ (φ (f x))
      map_add' := by simp
      map_smul' := by simp [map_smulₛₗ, inv]
      cont := σ.isometry.continuous.comp (φ.continuous.comp f.L.continuous) }
  map_add' _ _ := ContinuousLinearMap.ext fun _ => map_add σ _ _
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => map_mul σ _ _

lemma arg_apply (φ x) : f.arg φ x = σ (φ (f x)) := rfl

lemma arg_spec (φ x) : φ (f x) = σ (f.arg φ x) := (inv _).symm

lemma arg_id (φ) : (id A).arg φ = φ := rfl

lemma arg_comp [RingHomIsometric τ] [RingHomIsometric υ] [RingHomCompTriple σ τ υ]
    (g : SHom τ B R) (φ) :
    (g.comp f).arg φ = f.arg (g.arg φ) := by
  ext x
  apply υ.injective
  rw [← arg_spec, ← RingHomCompTriple.comp_apply (σ₁₂ := σ) (σ₂₃ := τ),
    ← arg_spec, ← arg_spec, comp_apply]

lemma arg_scale (φ t) :
    f.arg (B.testGr.scale (umap σ t) φ) = A.testGr.scale t (f.arg φ) := by
  ext x
  have hf : B.gr.scale (umap σ t) (f x) = f (A.gr.scale t x) :=
    f.isMap.degree.scale t x
  rw [arg_apply, testGr_scale, testGr_scale]
  simp [arg_apply, hf, coe_umap, inv]

lemma mapQ_degree : A.labelGr.SDegree B.labelGr 0 f.mapQ.toLinearMap :=
  .of_pres fun _ _ hx => B.label_homog.mpr (f.mapQ_pres (A.label_homog.mp hx))

end Arena.SHom

namespace Palette

section

variable (P T)

lemma res_gen {X' : C} (u : X' ⟶ X) (x) :
    (P.stage T).V.res u (P.gen T X x) = P.gen T X' (P.family.res T u x) :=
  P.slot.res_gen T A.relation u x

lemma d_gen (X x) :
    ((P.stage T).V.str X).d (P.gen T X x) =
      (P.stage T).sections.app X (A.relation.d (P.family.label T x)) :=
  P.slot.d_gen T A.relation X x

lemma entry_gen (X x) :
    (P.stage T).entry.app X x = P.gen T X (P.slot.part T X x) :=
  P.slot.stage_entry T A.relation X x

@[elab_as_elim]
lemma induction (X) {p : (P.stage T).V.obj X → Prop}
    (base : ∀ x, p ((P.stage T).sections.app X x))
    (gen : ∀ x, p (P.gen T X x))
    (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ x y, p x → p y → p (x*y))
    (x) : p x :=
  P.slot.stage_induction T A.relation X base gen add mul x

end

/-- Compatible fiber data. The induced map depends only on the maps on
base and middle trial terms. -/
def Bridge (P : Palette A L) (T : Trial ℂ C L) (Q : Palette B L') (U : Trial ℂ D L')
    (f : Arena.SHom σ A B) (m : T.M.obj X →ₛₗ[σ] U.M.obj Y) : Prop :=
  ∃ l : L →ₛₗ[σ] L', (∀ x, U.p Y (m x) = l (T.p X x)) ∧
    ∀ x, Q.σ (f.grade 2 x) = l (P.σ x)

namespace Bridge
variable {f : Arena.SHom σ A B} {g : Arena.SHom τ B R}
  {m : T.M.obj X →ₛₗ[σ] U.M.obj Y} {n : U.M.obj Y →ₛₗ[τ] W.M.obj Z}
  (h : P.Bridge T Q U f m)

lemma id : P.Bridge T P T (Arena.SHom.id A) (LinearMap.id (M := T.M.obj X)) :=
  ⟨.id, fun _ => rfl, fun _ => rfl⟩

lemma res {X' : C} (u : X' ⟶ X) : P.Bridge T P T (Arena.SHom.id A) (T.M.res u) :=
  ⟨.id, T.natural u, fun _ => rfl⟩

lemma comp [RingHomCompTriple σ τ υ] (h' : Q.Bridge U S W g n)
    (h : P.Bridge T Q U f m) : P.Bridge T S W (g.comp f) (n.comp m) := by
  obtain ⟨l',hm',hf'⟩ := h'
  obtain ⟨l,hm,hf⟩ := h
  refine ⟨l'.comp l, fun x => ?_, fun x => ?_⟩
  · rw [LinearMap.comp_apply, hm', hm, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, ← hf, ← hf']
    rfl

variable [RingHomIsometric σ]

include h in
def packets : P.family.packets T X →ₛₗ[σ] Q.family.packets U Y :=
  let v : P.family.packets T X →ₛₗ[σ] B.Tests →ₗ[ℂ] U.M.obj Y :=
    { toFun := fun x =>
        { toFun := fun φ => m (P.family.valF T x (f.arg φ))
          map_add' := by simp
          map_smul' := by simp [LinearMap.map_smulₛₗ, Arena.SHom.inv] }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [LinearMap.map_smulₛₗ] }
  Q.family.build U (f.mapQ.toLinearMap.comp (P.family.label T)) v
    (fun x => B.test_limited (v x)) fun x φ => by
      change U.p Y (m (P.family.valF T x (f.arg φ))) =
        Q.σ (B.probe φ (f.mapQ (P.family.label T x)))
      obtain ⟨_, hm, hf⟩ := h
      rw [hm, Family.lift, f.probe_mapQ_semi (f.arg_spec φ), hf]
      rfl

lemma label (x) :
    Q.family.label U (h.packets x) = f.mapQ (P.family.label T x) := rfl

lemma valF (x φ) :
    Q.family.valF U (h.packets x) φ = m (P.family.valF T x (f.arg φ)) := rfl

lemma degree : (P.family.packetGr T X).SDegree (Q.family.packetGr U Y) 0 h.packets := by
  refine .of_scale fun t x => Q.family.packets_ext U ?_ (fun φ => ?_)
  · rw [Family.label_scale, h.label, h.label, Family.label_scale]
    exact f.mapQ_degree.scale _ _
  · rw [Family.valF_scale, h.valF, h.valF, Family.valF_scale, f.arg_scale]

lemma exists_map :
    ∃ v : (P.stage T).V.obj X →ₛₗ[σ] (Q.stage U).V.obj Y,
      ((P.stage T).V.str X).IsMap ((Q.stage U).V.str Y) v ∧
      (∀ x, v ((P.stage T).sections.app X x) = (Q.stage U).sections.app Y (f x)) ∧
      (∀ x, v (P.gen T X x) = Q.gen U Y (h.packets x)) := by
  refine P.slot.stage_free T A.relation
    (((Q.stage U).sections.app Y).isMap.comp f.isMap)
    X ((Q.gen U Y).comp h.packets)
    (.of_pres fun _ _ hx => (Q.slot.degree_gen U B.relation Y).pres (h.degree.pres hx)) ?_
  intro x
  rw [LinearMap.comp_apply, d_gen, h.label, B.relation_d, f.mu_mapQ,
    ← map_neg, A.relation_d]
  rfl

def map := h.exists_map.choose

lemma isMap : ((P.stage T).V.str X).IsMap ((Q.stage U).V.str Y) h.map :=
  h.exists_map.choose_spec.1

lemma base (x) : h.map ((P.stage T).sections.app X x) = (Q.stage U).sections.app Y (f x) :=
  h.exists_map.choose_spec.2.1 x

lemma gen (x) : h.map (P.gen T X x) = Q.gen U Y (h.packets x) :=
  h.exists_map.choose_spec.2.2 x

lemma internal :
    ((P.stage T).internal.gr X).SDegree ((Q.stage U).internal.gr Y) 0 h.map := by
  refine P.slot.stage_internal T A.relation _ (fun t => (Q.stage U).internal.mul t Y) X
    _ h.isMap.mul ?_ ?_
  · intro i x hx
    change ((Q.stage U).internal.gr Y).Homog i (h.map ((P.stage T).sections.app X x))
    rw [h.base]
    exact Q.slot.internal_base U B.relation Y (f.homog hx)
  · intro i x hx
    change ((Q.stage U).internal.gr Y).Homog (i+1) (h.map (P.gen T X x))
    rw [h.gen]
    exact Q.slot.internal_gen U B.relation Y (h.degree.pres hx)

lemma part {x y} (e : m (T.i.app X x) = U.i.app Y y) :
    h.packets (P.slot.part T X x) = Q.slot.part U Y y := by
  refine Q.family.packets_ext U ?_ fun φ => ?_
  · rw [h.label, Family.Slot.label_part, Family.Slot.label_part, map_zero]
  · rw [h.valF, Family.Slot.valF_part, Family.Slot.valF_part, LinearMap.map_smulₛₗ, e]
    change σ (f.arg φ 1) • _ = _
    rw [← f.arg_spec, map_one]
    rfl

lemma entry {x y} (e : m (T.i.app X x) = U.i.app Y y) :
    h.map ((P.stage T).entry.app X x) = (Q.stage U).entry.app Y y := by
  rw [entry_gen, entry_gen, h.gen, h.part e]

lemma id_packets (x : P.family.packets T X) : id.packets x = x :=
  P.family.packets_ext T (by rw [label, Arena.SHom.mapQ_id]; rfl) (fun _ => rfl)

lemma id_map (x : (P.stage T).V.obj X) : id.map x = x := by
  induction x using P.induction T X with
  | base => rw [base]; rfl
  | gen => rw [gen, id_packets]
  | add _ _ hx hy => rw [map_add, hx, hy]
  | mul _ _ hx hy => rw [id.isMap.mul, hx, hy]

lemma res_packets {X' : C} (u : X' ⟶ X) (x : P.family.packets T X) :
    (res u).packets x = P.family.res T u x :=
  P.family.packets_ext T (by rw [label, Arena.SHom.mapQ_id]; rfl) (fun _ => rfl)

lemma res_map {X' : C} (u : X' ⟶ X) (x : (P.stage T).V.obj X) :
    (res u).map x = (P.stage T).V.res u x := by
  induction x using P.induction T X with
  | base => rw [base, Section.natural]; rfl
  | gen => rw [gen, res_packets, res_gen]
  | add _ _ hx hy => rw [map_add, hx, hy, map_add]
  | mul _ _ hx hy => rw [(res u).isMap.mul, hx, hy, map_mul]

lemma congr {f' : Arena.SHom σ A B} {m' : T.M.obj X →ₛₗ[σ] U.M.obj Y} (h' : P.Bridge T Q U f' m')
    (ef : ∀ x, f x = f' x) (em : ∀ x, m x = m' x) (x) :
    h.map x = h'.map x := by
  obtain rfl := Arena.SHom.ext' ef
  obtain rfl := LinearMap.ext em
  rfl

variable [RingHomIsometric τ] [RingHomIsometric υ] [RingHomCompTriple σ τ υ]

lemma comp_packets (h' : Q.Bridge U S W g n) (x) :
    (h'.comp h).packets x = h'.packets (h.packets x) := by
  refine S.family.packets_ext W ?_ fun φ => ?_
  · rw [label, Arena.SHom.mapQ_comp, label, label]
    rfl
  · rw [valF, valF, valF, Arena.SHom.arg_comp]
    rfl

lemma map_map (h' : Q.Bridge U S W g n) (x) :
    h'.map (h.map x) = (h'.comp h).map x := by
  induction x using P.induction T X with
  | base => rw [base, base, base]; rfl
  | gen => rw [gen, gen, gen, comp_packets]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | mul _ _ hx hy => rw [h.isMap.mul, h'.isMap.mul, hx, hy, (h'.comp h).isMap.mul]

end Bridge
end Palette
end OAI.NumberTheory.Langlands
