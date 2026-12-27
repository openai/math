module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
# Transport of parts and capacity

For `e : σ.Iso X Y`, `e.part` transports parts of X to parts of Y.
It respects operations and scales capacity.
Products: `e.prod d` and `Iso.pi`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped NNReal ENNReal

namespace BSD.Probe.Relabel
universe u v

namespace Iso
open RAb

section
variable {P : Probe.{u}} {σ τ : P.Relabel} {U : P.C}
  {X Y Z X' Y' Z' : P.RAb} (e : σ.Iso X Y)

@[elab_as_elim] theorem induction_app {motive : ∀ U, Y U → Prop}
    (h : ∀ U (x : X U), motive _ (e.app x)) (V : P.C) (y : Y V) :
    motive V y := by
  obtain ⟨U,rfl⟩ := σ.obj.surjective V
  obtain ⟨x,rfl⟩ := e.app.surjective y
  exact h U x

def pullPart (B : Y.Part) : X.Part where
  has x := B (e.app x)
  zero := by simp
  res f hx := by simpa using B.res (σ.map f) hx
  of_loc hx := B.of_loc (by rw [σ.loc_iff]; simpa)

theorem pullPart_apply (B : Y.Part) (x : X U) :
    e.pullPart B x ↔ B (e.app x) := .rfl

theorem mem_res_eqToHom {V : P.C} (h : V = U) (A : X.Part) (x : X U) :
    A (X.res (eqToHom h) x) ↔ A x := by subst h; simp

def part : X.Part ≃o Y.Part where
  toFun := e.symm.pullPart
  invFun := e.pullPart
  left_inv := by intro; ext; simp only [pullPart_apply, symm_app_app, mem_res_eqToHom]
  right_inv := by intro; ext; simp only [pullPart_apply, app_symm_app, mem_res_eqToHom]
  map_rel_iff' := by
    intro A B
    change e.symm.pullPart A ≤ e.symm.pullPart B ↔ A ≤ B
    refine ⟨fun h U x => ?_, fun h _ _ hx => h hx⟩
    have := @h _ (e.app x)
    simpa only [pullPart_apply, symm_app_app, mem_res_eqToHom]

@[simp] theorem part_symm_apply (B : Y.Part) (x : X U) :
    e.part.symm B x ↔ B (e.app x) := .rfl

@[simp] theorem part_app (A : X.Part) (x : X U) :
    e.part A (e.app x) ↔ A x := by rw [← part_symm_apply, OrderIso.symm_apply_apply]

theorem part_eq_iff (A : X.Part) (B : Y.Part) :
    e.part A = B ↔ ∀ {U} (x : X U), B (e.app x) ↔ A x := by
  rw [← e.part.symm.injective.eq_iff, OrderIso.symm_apply_apply, eq_comm, RAb.Part.ext_iff]
  exact Iff.rfl

theorem part_le_iff (A : X.Part) (B : Y.Part) :
    e.part A ≤ B ↔ ∀ ⦃U⦄ ⦃x : X U⦄, A x → B (e.app x) := by
  rw [← e.part.symm.le_iff_le, OrderIso.symm_apply_apply]
  exact Iff.rfl

@[simp] theorem part_refl (A : X.Part) :
    (refl X).part A = A := (part_eq_iff ..).mpr fun _ => .rfl

@[simp] theorem part_cast (h : σ = τ) :
    (e.cast h).part = e.part := by subst h; rfl

@[simp] theorem part_trans (d : τ.Iso Y Z) (A : X.Part) :
    (e.trans d).part A = d.part (e.part A) := by
  rw [part_eq_iff]; intro; simp [trans_app]

@[simp] theorem part_symm : e.symm.part = e.part.symm := by
  ext1; funext B; apply e.part.injective; rw [← part_trans]; simp

theorem part_preimage (d : σ.Iso X' Y') (A : X'.Part) (f : X ⟶ X') :
    e.part (A.preimage f) = (d.part A).preimage (e.conj d f) := by
  rw [part_eq_iff]; simp

theorem part_image (d : σ.Iso X' Y') (A : X.Part) (f : X ⟶ X') :
    d.part (A.image f) = (e.part A).image (e.conj d f) := by
  apply eq_of_forall_ge_iff
  intro B
  obtain ⟨B,rfl⟩ := d.part.surjective B
  rw [d.part.le_iff_le, Part.image_le_iff_le_preimage, Part.image_le_iff_le_preimage,
    ← part_preimage, e.part.le_iff_le]

@[simp] theorem part_zero : e.part 0 = 0 := map_bot e.part

@[simp] theorem part_neg (A : X.Part) : e.part (-A) = -e.part A := by
  rw [part_eq_iff]; intro U x
  rw [Part.neg_apply, Part.neg_apply, ← map_neg, part_app]

@[simp] theorem part_cost (A : X.Part) (x : X U) :
    (e.part A).cost (e.app x) = σ.scale * A.cost x := by
  unfold Part.cost
  rw [σ.cost_eq]
  simp

@[simp] theorem h_part (A B : X.Part) :
    h (e.part A) (e.part B) = σ.scale * h A B := by
  unfold h
  rw [← σ.obj.iSup_comp]
  simp only [ENNReal.mul_iSup]
  refine iSup_congr fun U => ?_
  rw [← (e.app (U := U)).toEquiv.iSup_comp]
  simp

include e in
theorem entropy_eq : Y.entropy = σ.scale * X.entropy := by
  simpa only [map_top, map_bot, entropy] using e.h_part ⊤ ⊥

section
variable (d : σ.Iso X' Y')

def prod : σ.Iso (X.prod X') (Y.prod Y') :=
  ofApp (e.app.prodCongr d.app) (fun _ _ => Prod.ext (e.natural ..) (d.natural ..))

@[simp] theorem prod_app_fst (x : X.prod X' U) : ((e.prod d).app x).1 = e.app x.1 := rfl
@[simp] theorem prod_app_snd (x : X.prod X' U) : ((e.prod d).app x).2 = d.app x.2 := rfl

@[simp] theorem conj_fst : (e.prod d).conj e (fst _ _) = fst _ _ :=
  (conj_eq_iff_app ..).mpr fun _ => rfl
@[simp] theorem conj_snd : (e.prod d).conj d (snd _ _) = snd _ _ :=
  (conj_eq_iff_app ..).mpr fun _ => rfl


@[simp] theorem conj_pair (a : σ.Iso Z Z') (f : Z ⟶ X) (g : Z ⟶ X') :
    a.conj (e.prod d) (pair f g) = pair (a.conj e f) (a.conj d g) := by
  rw [conj_eq_iff_app]; intros
  exact Prod.ext (by simp) (by simp)

@[simp] theorem part_prod (A : X.Part) (B : X'.Part) :
    (e.prod d).part (A.prod B) = (e.part A).prod (d.part B) := by
  rw [part_eq_iff]; simp

end

@[simp] theorem part_add (A B : X.Part) : e.part (A + B) = e.part A + e.part B := by
  rw [← Part.image_add_prod, part_image (e.prod e)]
  simp [Part.image_add_prod]

@[simp] theorem part_sub (A B : X.Part) : e.part (A - B) = e.part A - e.part B := by
  simp [sub_eq_add_neg]

def partAdd : X.Part ≃+ Y.Part :=
  { e.part with map_add' := e.part_add }

@[simp] theorem part_sum {ι : Type*} (s : Finset ι) (A : ι → X.Part) :
    e.part (∑ i ∈ s, A i) = ∑ i ∈ s, e.part (A i) := map_sum e.partAdd ..

@[simp] theorem part_nsmul (n : ℕ) (A : X.Part) :
    e.part (n • A) = n • e.part A := map_nsmul e.partAdd ..

@[simp] theorem part_zsmul (n : ℤ) (A : X.Part) :
    e.part (n • A) = n • e.part A := by
  cases n with
  | ofNat => exact e.part_nsmul _ _
  | negSucc n =>
    change e.part (- ((n+1) • A)) = -( (n+1) • _)
    simp

end

section

variable {P : Probe.{max u v}} {σ : P.Relabel} {U : P.C} {ι κ : Type v}
  {X : ι → P.RAb} {Y : κ → P.RAb} {Y' : ι → P.RAb}

def pi (e : ∀ i, σ.Iso (X i) (Y' i)) : σ.Iso (RAb.pi X) (RAb.pi Y') :=
  ofApp (AddEquiv.piCongrRight (fun i => (e i).app)) (fun _ _ => funext (fun i => (e i).natural ..))

@[simp] theorem pi_app (e : ∀ i, σ.Iso (X i) (Y' i)) (x : RAb.pi X U) (i : ι) :
    (pi e).app x i = (e i).app (x i) := rfl

@[simp] theorem conj_proj (e : ∀ i, σ.Iso (X i) (Y' i)) (i : ι) :
    (pi e).conj (e i) (proj X i) = proj Y' i :=
  (conj_eq_iff_app ..).mpr fun _ => rfl

@[simp] theorem conj_piLift {S T : P.RAb} (a : σ.Iso S T)
    (e : ∀ i, σ.Iso (X i) (Y' i)) (f : ∀ i, S ⟶ X i) :
    a.conj (pi e) (piLift f) = piLift (fun i => a.conj (e i) (f i)) := by
  rw [conj_eq_iff_app]; intros; funext i; simp

@[simp] theorem part_pi (e : ∀ i, σ.Iso (X i) (Y' i)) (A : ∀ i, (X i).Part) :
    (pi e).part (Part.pi A) = Part.pi (fun i => (e i).part (A i)) := by
  rw [part_eq_iff]; simp

variable (r : ι ≃ κ) (e : ∀ i, σ.Iso (X i) (Y (r i)))

def piReindexIso (Y : κ → P.RAb) : RAb.pi (Y ∘ r) ≅ RAb.pi Y where
  hom := ⟨fun {U} x => Equiv.piCongrLeft (fun j => Y j U) r x, by
      intros; funext j; obtain ⟨i,rfl⟩ := r.surjective j; simp,
    by intros; funext j; obtain ⟨i,rfl⟩ := r.surjective j; rw [pi_add]; simp⟩
  inv := piLift fun i => proj Y (r i)
  hom_inv_id := RAb.hom_ext _ _ (fun x => funext fun i => Equiv.piCongrLeft_apply_apply ..)
  inv_hom_id := RAb.hom_ext _ _ (fun x => funext fun j => by
    obtain ⟨i,rfl⟩ := r.surjective j; exact Equiv.piCongrLeft_apply_apply ..)

def piReindex : σ.Iso (RAb.pi X) (RAb.pi Y) :=
  (pi e).post (piReindexIso r Y)

@[simp] theorem piReindex_app (x : RAb.pi X U) (i : ι) :
    (piReindex r e).app x (r i) = (e i).app (x i) :=
  Equiv.piCongrLeft_apply_apply (fun j => Y j (σ.obj U)) r ((pi e).app x) i

@[simp] theorem conj_proj_reindex (i : ι) :
    (piReindex r e).conj (e i) (proj X i) = proj Y (r i) := by
  rw [conj_eq_iff_app]; simp

theorem part_pi_reindex {A : ∀ i, (X i).Part} {B : ∀ j, (Y j).Part}
    (h : ∀ i, (e i).part (A i) = B (r i)) :
    (piReindex r e).part (Part.pi A) = Part.pi B := by
  rw [part_eq_iff]
  intro U x
  rw [Part.pi_apply, Part.pi_apply, ← r.forall_congr_right]
  simp [← h]

end
end Iso

/-- A relabeling action on `X`. -/
structure Action {P : Probe.{u}} {G : Type*} [Monoid G] (ρ : G →* P.Relabel) (X : P.RAb) where
  act (g : G) : (ρ g).Iso X X
  act_one : act 1 = (Iso.refl X).cast (map_one ρ).symm
  act_mul (g h : G) : act (g * h) = ((act h).trans (act g)).cast (map_mul ρ _ _).symm

namespace Action

open RAb

section

variable {P : Probe.{u}} {G : Type*} [Monoid G] {ρ : G →* P.Relabel}
  {X Y Z : P.RAb} {U : P.C} (a : Action ρ X) (b : Action ρ Y)

@[ext] theorem ext {a a' : Action ρ X} (h : ∀ g, a.act g = a'.act g) : a = a' := by
  cases a; cases a'; cases funext h; rfl

theorem app_one (x : X U) :
    (a.act 1).app x = X.res (eqToHom (by simp)) x := by
  rw [act_one, Iso.cast_app, Iso.refl_app]

theorem app_mul (g h : G) (x : X U) :
    (a.act (g*h)).app x =
      X.res (eqToHom (by rw [map_mul]; rfl)) ((a.act g).app ((a.act h).app x)) := by
  rw [act_mul, Iso.cast_app, Iso.trans_app]

@[simp] theorem conj_one (f : X ⟶ Y) :
    (a.act 1).conj (b.act 1) f = f := by simp [act_one]

theorem conj_mul (g h : G) (f : X ⟶ Y) :
    (a.act (g*h)).conj (b.act (g*h)) f =
      (a.act g).conj (b.act g) ((a.act h).conj (b.act h) f) := by simp [act_mul]

@[simp] theorem part_one (A : X.Part) : (a.act 1).part A = A := by simp [act_one]

theorem part_mul (g h : G) (A : X.Part) :
    (a.act (g*h)).part A = (a.act g).part ((a.act h).part A) := by simp [act_mul]

def prod : Action ρ (X.prod Y) where
  act g := (a.act g).prod (b.act g)
  act_one := by ext; rw [Iso.cast_app, Iso.refl_app]; apply Prod.ext <;> simp [app_one]
  act_mul := by intros; ext; rw [Iso.cast_app, Iso.trans_app]; apply Prod.ext <;> simp [app_mul]

@[simp] theorem prod_act (g : G) : (a.prod b).act g = (a.act g).prod (b.act g) := rfl

theorem act_congr {g h} (p : g = h) :
    a.act g = (a.act h).cast (congrArg ρ p.symm) := by subst p; rfl

def comp {H : Type*} [Monoid H] (t : H →* G) : Action (ρ.comp t) X where
  act h := a.act (t h)
  act_one := by
    exact (a.act_congr (map_one t)).trans (by rw [a.act_one, Iso.cast_cast])
  act_mul g h := by
    exact (a.act_congr (map_mul t g h)).trans (by rw [a.act_mul, Iso.cast_cast])

@[simp] theorem comp_act {H : Type*} [Monoid H] (t : H →* G) (h : H) :
    (a.comp t).act h = a.act (t h) := rfl

variable {σ : P.Relabel} {X' Y' : P.RAb}

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Iso.mono_ext {e e' : σ.Iso X Y} (d : σ.Iso X' Y')
    (f : X ⟶ X') [Mono f] (h : e.conj d f = e'.conj d f) : e = e' := by
  apply congrArg Iso.mk; apply CategoryTheory.Iso.ext
  have hm : Mono (e.conj d f) := (e.mono_conj_iff d f).mpr inferInstance
  rw [← cancel_mono (σ.pull.map (e.conj d f)), Iso.conj_comm, h, Iso.conj_comm]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Iso.epi_ext {d d' : σ.Iso X' Y'} (e : σ.Iso X Y)
    (f : X ⟶ X') [Epi f] (h : e.conj d f = e.conj d' f) : d = d' := by
  apply congrArg Iso.mk; apply CategoryTheory.Iso.ext
  rw [← cancel_epi f, ← e.conj_comm, h, Iso.conj_comm]

def ofMono (f : Y ⟶ X) [Mono f] (t : ∀ g, (ρ g).Iso Y Y)
    (ht : ∀ g, (t g).conj (a.act g) f = f) : Action ρ Y where
  act := t
  act_one := Iso.mono_ext (a.act 1) f (by rw [ht, act_one]; simp)
  act_mul g h := Iso.mono_ext (a.act (g*h)) f (by rw [ht, act_mul]; simp [ht])

def ofEpi (f : X ⟶ Y) [Epi f] (t : ∀ g, (ρ g).Iso Y Y)
    (ht : ∀ g, (a.act g).conj (t g) f = f) : Action ρ Y where
  act := t
  act_one := Iso.epi_ext (a.act 1) f (by rw [ht, act_one]; simp)
  act_mul g h := Iso.epi_ext (a.act (g*h)) f (by rw [ht, act_mul]; simp [ht])

def transfer (i : X ≅ Y) : Action ρ Y :=
  a.ofEpi i.hom (fun g => ((a.act g).pre i.symm).post i) (by
    intro g
    rw [Iso.conj_eq_iff]
    simp [Iso.pre, Iso.post])

@[simp] theorem transfer_act (i : X ≅ Y) (g : G) :
    (a.transfer i).act g = ((a.act g).pre i.symm).post i := rfl

end

section
variable {P : Probe.{max u v}} {G : Type*} [Monoid G] {ρ : G →* P.Relabel} {ι : Type v}
  {X : ι → P.RAb} (a : ∀ i, Action ρ (X i))

def pi : Action ρ (RAb.pi X) where
  act g := Iso.pi (fun i => (a i).act g)
  act_one := by apply Iso.ext; intros; rw [Iso.cast_app, Iso.refl_app]; funext i; simp [app_one]
  act_mul := by intros; apply Iso.ext; intros; rw [Iso.cast_app, Iso.trans_app]; funext i; simp [app_mul]

@[simp] theorem pi_act (g : G) : (pi a).act g = Iso.pi (fun i => (a i).act g) := rfl

end


variable {P : Probe.{u}} {G : Type*} [Group G] {ρ : G →* P.Relabel}
  {X Y : P.RAb} (a : Action ρ X) (b : Action ρ Y)

theorem act_inv (g : G) :
    a.act g⁻¹ = (a.act g).symm.cast (map_inv ρ g).symm := by
  suffices (a.act g⁻¹).cast (map_inv ρ g) = (a.act g).symm by
    rw [← this, Iso.cast_cast, Iso.cast_rfl]
  ext U x
  apply (a.act g).app.injective
  rw [Iso.app_symm_app, Iso.cast_app, ← Iso.natural, map_eqToHom]
  have h := a.app_mul g g⁻¹ x
  rw [a.act_congr (mul_inv_cancel _), Iso.cast_app, app_one] at h
  apply_fun (X.res (eqToHom (show (ρ g).obj ((ρ g)⁻¹.obj U) = (ρ (g*g⁻¹)).obj U by
    rw [mul_inv_cancel, map_one, obj_inv_obj]; rfl))) at h
  simp only [← X.res_comp, eqToHom_trans] at h
  exact h.symm

theorem conj_inv (g : G) :
    (a.act g⁻¹).conj (b.act g⁻¹) = ((a.act g).conj (b.act g)).symm := by simp [act_inv]

theorem part_inv (g : G) :
    (a.act g⁻¹).part = (a.act g).part.symm := by simp [act_inv]

end Action
end BSD.Probe.Relabel

end OAI.NumberTheory.BirchSwinnertonDyer
