module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Sun

/-!
# Assembling operations in the exact real realization

Given data respecting increases on sampled sections, respecting supports,
and bounded with weight zero, extend to a global operation. Naturality tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter
open P2 P3.Vol BSD.Bound

variable {C : Context} {W : WX C}
variable {X Y : Daylit W} {d b c : W.T} {R S : W.arch.Cat}

@[reassoc] lemma Sample.shot_cmp
    (r : Sample X d R) (s : Sample X d S)
    (i : W.α) (f : (Γ X).obj d ⟶ (Γ X).obj d) :
    r.shot r i f ≫ r.shot s i (𝟙 _) = r.shot s i (𝟙 _) ≫ s.shot s i f := by
  rw [← r.shot_comp,← r.shot_comp,Category.comp_id,Category.id_comp]

instance (r : Sample X d R) (s : Sample Y b S)
    (i : W.α) (f : (Γ X).obj d ⟶ (Γ Y).obj b) [IsIso f] :
    IsIso (r.shot s i f) := by unfold Sample.shot; infer_instance

lemma high_sample (h : IsPMat W.rays X) :
    ∀ᶠ d in W.rays.high, ∃ R, Nonempty (Sample X d R) :=
  h.repr_high.mono fun _ => RepBy.exists_repBy

section
variable (h : IsPMat W.rays X) (k : IsPMat W.rays Y)
include h k

lemma ext_shot {f g : X ⟶ Y}
    (z : ∀ {d R S} (r : Sample X d R) (s : Sample Y d S) i,
      r.shot s i ((Γmap f).app d) = r.shot s i ((Γmap g).app d)) : f = g := by
  refine h.toIsSheaf.ext_high k.toIsSheaf ?_
  filter_upwards [high_sample h,high_sample k] with d ⟨R,⟨r⟩⟩ ⟨S,⟨s⟩⟩
  exact r.shot_ext s _ _ (z r s)

omit k in
lemma ext_see {f g : X ⟶ X}
    (z : ∀ {d R} (r : Sample X d R) i, r.see i f = r.see i g) : f = g := by
  refine h.toIsSheaf.ext_high h.toIsSheaf ?_
  filter_upwards [high_sample h] with d ⟨R,⟨r⟩⟩
  exact r.shot_ext r _ _ (z r)

lemma ext_sat {f g : Sat X Y c}
    (z : ∀ {d R S} (r : Sample X d R) (s : Sample Y (d+c) S) i,
      r.shot s i (f.Γ.app d _ le_rfl) = r.shot s i (g.Γ.app d _ le_rfl)) :
    f = g := by
  refine Sat.ext_Γ_high h.toIsSheaf k.toIsSheaf ?_
  filter_upwards [high_sample h,(W.rays.high_shift c).eventually (high_sample k)]
    with d ⟨R,⟨r⟩⟩ ⟨S,⟨s⟩⟩
  exact r.shot_ext s _ _ (z r s)

lemma natural_shot {f : X ⟶ X} {g : Y ⟶ Y} (a : X ⟶ Y)
    (z : ∀ {d R S} (r : Sample X d R) (s : Sample Y d S) i,
      (r.see i f).coeHom ≫ r.shot s i ((Γmap a).app d) =
        r.shot s i ((Γmap a).app d) ≫ (s.see i g).coeHom) :
    f ≫ a = a ≫ g := by
  refine ext_shot h k (fun r s i => ?_)
  rw [Γmap_comp, Γmap_comp,NatTrans.comp_app,NatTrans.comp_app,
    r.shot_comp r, r.shot_comp s]
  exact z r s i

lemma natural_shot_sat {f : X ⟶ X} {g : Y ⟶ Y} (a : Sat X Y c)
    (z : ∀ {d R S} (r : Sample X d R) (s : Sample Y (d+c) S) i,
      (r.see i f).coeHom ≫ r.shot s i (a.Γ.app d _ le_rfl) =
        r.shot s i (a.Γ.app d _ le_rfl) ≫ (s.see i g).coeHom) :
    a.prepend f = a.append g := by
  refine ext_sat h k (fun r s i => ?_)
  rw [Sat.Γ_prepend,Sat.Γ_append,Sat.prepend_app,Sat.append_app,
    r.shot_comp r, r.shot_comp s]
  exact z r s i

private lemma lift_high {p : W.T → Prop} (hp : ∀ᶠ d in W.rays.high, p d)
    (a : ∀ d, p d → ((Γ X).obj d ⟶ (Γ Y).obj d))
    (n : ∀ {d e} (hd : p d) (he : p e) (u : d ⟶ e),
      a _ hd ≫ (Γ Y).map u = (Γ X).map u ≫ a _ he) :
    ∃ f : X ⟶ Y, ∀ d (hd : p d), (Γmap f).app d = a d hd := by
  obtain ⟨f,hf⟩ := h.toIsSheaf.sat_lift_high (d := 0) k.toIsSheaf hp
    (fun d hd => a d hd ≫ (Γ Y).map (homOfLE (add_zero d).ge)) (by
      intro x y hx hy u
      rw [← Category.assoc,← n hx,Category.assoc,Category.assoc,
        ← (Γ Y).map_comp, ← (Γ Y).map_comp,homOfLE_comp,homOfLE_comp])
  refine ⟨f.nat,fun d hd => ?_⟩
  change f.Γ.app d d (add_zero d).le = _
  rw [← f.Γ.post (x:=d) le_rfl (homOfLE (add_zero d).le),hf d hd,Category.assoc,
    ← (Γ Y).map_comp]
  simp

end

/-- A sectionwise operator prescription. -/
abbrev Pattern (X : Daylit W) :=
  ∀ {d R}, Sample X d R → (i : W.α) → End ((W.arch.eval i).obj R)

namespace Pattern

def Seen (p : Pattern X) (f : X ⟶ X) : Prop :=
  ∀ {d R} (r : Sample X d R) (i : W.α), r.see i f = p r i

structure Coherent (p : Pattern X) : Prop where
  supported {d : _} {R : _} (r : Sample X d R) (i : W.α) :
    p r i ∈ W.arch.supportedRing i R
  weight {d : _} {R : _} (r : Sample X d R) :
    Weight W.b.u (fun _ => 0) (fun i => (p r i).coeHom)
  compatible {d b : _} {R S : _} (r : Sample X d R) (s : Sample X b S) (i : W.α) (u : d ⟶ b) :
    (p r i).coeHom ≫ r.shot s i ((Γ X).map u) = r.shot s i ((Γ X).map u) ≫ (p s i).coeHom

variable {p : Pattern X} (hp : Coherent p) (light : W.b.Light)
include hp light

private lemma sectionLift (r : Sample X d R) :
    ∃ a : (Γ X).obj d ⟶ (Γ X).obj d,
      ∀ {S} (s : Sample X d S) i, s.shot s i a = (p s i).coeHom := by
  obtain ⟨f,hf⟩ := W.arch.eval_full_light light (fun i => (p r i).coeHom) (hp.supported r) (hp.weight r)
  let a := r.back r f
  have e i : r.shot r i a = (p r i).coeHom := by
    rw [Sample.shot, RepBy.send_back]; exact hf i
  refine ⟨a,fun s i => ?_⟩
  have z := hp.compatible r s i (𝟙 _)
  rw [(Γ X).map_id] at z
  rw [← cancel_epi (r.shot s i (𝟙 _)),← Sample.shot_cmp, e,z]

lemma Coherent.exists_seen (h : IsPMat W.rays X) :
    ∃ f, Seen p f := by
  let q d := ∃ R, Nonempty (Sample X d R)
  have hd (d) (hq : q d) : ∃ a : (Γ X).obj d ⟶ (Γ X).obj d,
      ∀ {S} (s : Sample X d S) i, s.shot s i a = (p s i).coeHom :=
    let ⟨_,⟨r⟩⟩ := hq
    sectionLift hp light r
  choose a ha using hd
  obtain ⟨f,hf⟩ := lift_high h h (high_sample h) a (by
    rintro d e ⟨_,⟨r⟩⟩ ⟨_,⟨s⟩⟩ u
    refine r.shot_ext s _ _ (fun i => ?_)
    rw [r.shot_comp r, r.shot_comp s,ha,ha,hp.compatible])
  refine ⟨f,fun r i => ?_⟩
  apply End.coeHom_injective
  rw [Sample.see_coeHom,hf _ ⟨_,⟨r⟩⟩,ha]


omit hp light

open Classical in
@[no_expose] def lift {A : Prop} (p : A → Pattern X) : X ⟶ X :=
  if h : ∃ f, ∀ a : A, Seen (p a) f then h.choose else 0

lemma lift_seen (light : W.b.Light) (h : IsPMat W.rays X)
    {A : Prop} (p : A → Pattern X) (a : A) (hp : Coherent (p a)) :
    Seen (p a) (lift p) := by
  have z : ∃ f, ∀ a : A, Seen (p a) f :=
    let ⟨f,hf⟩ := hp.exists_seen light h
    ⟨f,fun _ => hf⟩
  rw [lift,dite_eq_left z]
  intro _ _ r i; exact z.choose_spec a r i

end Pattern

variable (W) in
lemma support_closed (i : W.α) (R : W.arch.Cat) :
    IsClosed (W.arch.supportedRing i R : Set (End ((W.arch.eval i).obj R))) :=
  W.arch.closed_supportedRing i (C.R.realSupport_closed _)

variable (W) in
lemma support_scalar (i : W.α) (R : W.arch.Cat) (a : ℝ) :
    a • 1 ∈ W.arch.supportedRing i R :=
  W.arch.scalar_mem i a ((C.R.realSupport _).algebraMap_mem a)

/-- Support algebra in the real context. -/
def supportAlg (W : WX C) (i : W.α) (R : W.arch.Cat) :
    Subalgebra ℝ (End ((W.arch.eval i).obj R)) where
  __ := W.arch.supportedRing i R
  algebraMap_mem' := support_scalar W i R

/-! ### Scalar operations -/

/-- Moderate real scalar. Use for a PMat in a light budget. -/
@[no_expose] def tint (X : Daylit W) (a : W.α → ℝ) : X ⟶ X :=
  Pattern.lift (A:=True) (fun _ {_ _} _ i => a i • 1)

section
variable (light : W.b.Light) (h : IsPMat W.rays X) (k : IsPMat W.rays Y)
  {a b : W.α → ℝ} (ha : Moderate W.b.u a) (hb : Moderate W.b.u b)
include light h

include ha in
lemma see_tint (r : Sample X d R) (i : W.α) :
    r.see i (tint X a) = a i • 1 :=
  Pattern.lift_seen light h (fun (_ : True) {_ _} _ i => a i • 1) trivial
    { supported := fun _ i => support_scalar W i _ _
      weight := fun _ => ScaledWeight.id.smul_moderate (a:=a) ha.abs
      compatible := fun _ _ _ _ => by
        simp only [End.coeHom_smul,End.coeHom_one,Linear.smul_comp,Linear.comp_smul,
          Category.id_comp,Category.comp_id] } r i

lemma tint_zero : tint X (fun _ => 0) = 0 := by
  refine ext_see h (fun r i => ?_)
  rw [see_tint light h (.const ..),zero_smul,r.see_zero]

lemma tint_one : tint X (fun _ => 1) = 𝟙 _ := by
  refine ext_see h (fun r i => ?_)
  rw [see_tint light h (.const ..),one_smul,r.see_id]

include ha hb in
lemma tint_add :
    tint X (fun i => a i + b i) = tint X a + tint X b := by
  refine ext_see h (fun r i => ?_)
  rw [r.see_add, see_tint light h ha, see_tint light h hb,
    see_tint light h (ha.add hb), add_smul]

include ha hb in
lemma tint_mul :
    tint X (fun i => a i * b i) = tint X a ≫ tint X b := by
  refine ext_see h (fun r i => ?_)
  rw [r.see_comp, see_tint light h ha, see_tint light h hb,
    see_tint light h (ha.mul hb), mul_comm, mul_smul, smul_mul_assoc,one_mul]

include k ha

@[reassoc] lemma tint_natural (f : X ⟶ Y) :
    tint X a ≫ f = f ≫ tint Y a := by
  refine natural_shot h k f (fun r s i => ?_)
  simp only [see_tint light h ha,see_tint light k ha,End.coeHom_smul,
    End.coeHom_one,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]

lemma tint_sat (f : Sat X Y c) :
    f.prepend (tint X a) = f.append (tint Y a) := by
  refine natural_shot_sat h k f (fun r s i => ?_)
  simp only [see_tint light h ha,see_tint light k ha,End.coeHom_smul,
    End.coeHom_one,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]

end

/-! ### Testing along a transaction -/

variable {V : WX C} {Z : Daylit V}
  {K : W.arch.Cat ⥤ V.arch.Cat} [K.Additive] {τ : TMap W.T V.T}
  (G : Txn (Obj.change K) τ X Z)
  {ι : V.α → W.α}

/-- Evaluation connectors along a change of category. -/
abbrev Beam (ι : V.α → W.α) (K : W.arch.Cat ⥤ V.arch.Cat) (j : V.α) :=
  W.arch.eval (ι j) ⟶ K ⋙ V.arch.eval j

namespace Sample
variable (r : Sample X d R)

/-- New sampler via transaction. -/
def txn : Sample Z (τ d) (K.obj R) :=
  (r.change K).pre (G.app d).symm

lemma txn_send :
    (r.change K).send (r.txn G) (G.app d).hom = 𝟙 _ := by
  refine (RepBy.Rel.symm (i := Iso.refl (K.obj R))
    ((r.change K).rel_pre (G.app d).symm)).send

lemma txn_iff (f : X ⟶ X) (g : Z ⟶ Z) :
    (Obj.change K).map ((Γmap f).app d) ≫ (G.app d).hom =
        (G.app d).hom ≫ (Γmap g).app (τ d) ↔
      K.map (r.send r ((Γmap f).app d)) =
        (r.txn G).send (r.txn G) ((Γmap g).app (τ d)) := by
  rw [← RepBy.send_inj (r.change K) (r.txn G),
    RepBy.send_comp _ (r.change K), RepBy.send_comp _ (r.txn G),
    txn_send,Category.comp_id,Category.id_comp,RepBy.change_send]

end Sample

def Beam.atObj {j : V.α} (a : Beam ι K j) (R : W.arch.Cat) :
    (W.arch.eval (ι j)).obj R ⟶ (V.arch.eval j).obj (K.obj R) := a.app R

omit [K.Additive] in
lemma Sample.see_beam (r : Sample X d R) {j : V.α} (a : Beam ι K j) (f : X ⟶ X) :
    (r.see (ι j) f).coeHom ≫ a.atObj R =
      a.atObj R ≫ (V.arch.eval j).map (K.map (r.send r ((Γmap f).app d))) :=
  a.naturality _

lemma Sample.see_txn (r : Sample X d R) {j : V.α} (a : Beam ι K j)
    {f : X ⟶ X} {g : Z ⟶ Z} (h : G.NatRel G f g) :
    (r.see (ι j) f).coeHom ≫ a.atObj R =
      a.atObj R ≫ ((r.txn G).see j g).coeHom := by
  rw [see_beam,(r.txn_iff G f g).mp (h d)]
  rfl

lemma txn_of_beam (lit : W.arch.Illuminates V.arch ι K)
    (rays : τ.Rays W.rays V.rays)
    (h : IsPMat W.rays X) (k : IsPMat V.rays Z)
    {f : X ⟶ X} {g : Z ⟶ Z}
    (z : ∀ {d R} (r : Sample X d R) (j : V.α) (a : Beam ι K j),
      (r.see (ι j) f).coeHom ≫ a.atObj R =
        a.atObj R ≫ ((r.txn G).see j g).coeHom) :
    G.NatRel G f g := by
  refine Txn.natRel_high rays k.toIsWeak ?_
  filter_upwards [high_sample h] with d ⟨R,⟨r⟩⟩
  exact (r.txn_iff G f g).mpr (lit.ext _ _ fun j a =>
    (r.see_beam (ι:=ι) a f).symm.trans (z r j a))

lemma tint_txn (lit : W.arch.Illuminates V.arch ι K)
    (rays : τ.Rays W.rays V.rays)
    (hW : W.b.Light) (hV : V.b.Light)
    (h : IsPMat W.rays X) (k : IsPMat V.rays Z)
    {p : W.α → ℝ} (hp : Moderate W.b.u p) (hq : Moderate V.b.u (p ∘ ι)) :
    G.NatRel G (tint X p) (tint Z (p ∘ ι)) := by
  refine txn_of_beam G lit rays h k (fun r j a => ?_)
  simp only [see_tint hW h hp, see_tint hV k hq,
    End.coeHom_smul,End.coeHom_one,Linear.smul_comp,Linear.comp_smul,
    Category.id_comp,Category.comp_id,Function.comp_apply]

lemma MarkCRT.dial_beam (h : MarkCRT X) (k : MarkCRT Z)
    {x : W.I} {z : V.I} (m : Marked X x) (n : Marked Z z)
    (sync : Sync τ ι x z)
    (r : Sample X d R) {j} (a : Beam ι K j) :
    (h.dial m r (ι j)).Through (k.dial n (r.txn G) j) (a.atObj R) :=
  fun U => r.see_txn G a (h.txn k m n sync G (fun _ => U))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
