module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Duplicate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Ideal
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Ramps in a unipotent cell -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Polaris.Cart

open Common TruncPath CategoryTheory
open scoped TensorProduct

variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module ℂ X] [Module ℂ Y]
  {S : Subalgebra ℂ (I → ℂ)}
  {U : ℕ → Submodule ℂ X} {V : ℕ → Submodule ℂ Y} {d : ℕ}

/-- Subspace transfer by unipotent, regular comparison maps,
as the parameters vary. We work pointwise in a fixed fiber. -/
def Ramp (S : Subalgebra ℂ (I → ℂ)) (U : ℕ → Submodule ℂ X)
    (F G : I → Submodule ℂ X) : Prop :=
  ∃ L : I → Module.End ℂ X, Reg S L ∧
    (∀ i, Raises U (1 - L i)) ∧
    ∀ i, ∀ x ∈ F i, L i x ∈ G i

variable {F G : I → Submodule ℂ X}

lemma Ramp.graded (r : Ramp S U F G) (h : Antitone U) (i : I) (n : ℕ) :
    F i ⊓ U n ⊔ U (n+1) ≤ G i ⊓ U n ⊔ U (n+1) := by
  obtain ⟨L, -, hr, hm⟩ := r
  refine sup_le ?_ le_sup_right
  rintro x ⟨hf, hx⟩
  have e : x - L i x ∈ U (n+1) := hr i n x hx
  refine Submodule.mem_sup.mpr ⟨L i x, ⟨hm i x hf, ?_⟩, _, e, add_sub_cancel ..⟩
  rw [← sub_sub_cancel x (L i x)]
  exact sub_mem hx (h (Nat.le_succ n) e)

/-- Bidirectional ramps from the origin. -/
def Gradient (S : Subalgebra ℂ (I → ℂ)) (U : ℕ → Submodule ℂ X)
    (A : Submodule ℂ X) (F : I → Submodule ℂ X) : Prop :=
  Ramp S U (fun _ => A) F ∧ Ramp S U F (fun _ => A)

variable {A C : Submodule ℂ X}

lemma Gradient.same (h : Gradient S U A F) (u : Antitone U) (i) : SameGr U A (F i) :=
  fun n => le_antisymm (h.1.graded u i n) (h.2.graded u i n)

lemma Gradient.reg [FiniteDimensional ℂ X] (h : Gradient S U A F) (u : FinFil U d)
    (hc : Split U C A) : Reg S (fun i => Split.pr C (F i)) := by
  obtain ⟨_, hl, hr, hm⟩ := h.1
  exact Split.reg_change u (fun _ => hc) (fun i => hc.vary u (h.same u.anti i)) hm hr hl (.const _)

lemma raises_pr (u : FinFil U d) {B} (hc : Split U C A) (g : SameGr U A B) :
    Raises U (Split.pr C B - Split.pr C A) := by
  have hb := hc.vary u g
  intro n x hx
  have h : x - Split.pr C A x ∈ B ⊓ U n ⊔ U (n+1) := by
    rw [← g n]
    exact Submodule.mem_sup_left ⟨hc.sub u x, sub_mem hx (hc.preserves u hx)⟩
  obtain ⟨y, ⟨hy, -⟩, z, hz, e⟩ := Submodule.mem_sup.mp h
  have eq := congrArg (Split.pr C B) e
  rw [map_add, hb.right u hy, zero_add, map_sub, hb.left u (hc.mem u x)] at eq
  rw [LinearMap.sub_apply, ← eq]
  exact hb.preserves u hz

lemma ramp_pr (u : FinFil U d) (hc : ∀ i, Split U C (F i))
    (he : ∀ i, SameGr U (F i) (G i))
    (hf : Reg S (fun i => Split.pr C (F i))) (hg : Reg S (fun i => Split.pr C (G i))) :
    Ramp S U F G := by
  refine ⟨_, (Reg.const 1).sub (hg.sub hf), fun i => ?_, fun i x hx => ?_⟩
  · simpa only [sub_sub_cancel] using raises_pr u (hc i) (he i)
  · simp only [LinearMap.sub_apply, (hc i).right u hx, sub_zero]
    exact ((hc i).vary u (he i)).sub u x

lemma gradient_pr (u : FinFil U d) (he : ∀ i, SameGr U A (F i))
    (hq : ∀ C, Split U C A → Reg S (fun i => Split.pr C (F i))) :
    Gradient S U A F := by
  obtain ⟨C, hc⟩ := Split.exists_split u A
  exact ⟨ramp_pr u (fun _ => hc) he (.const _) (hq _ hc),
    ramp_pr u (fun i => hc.vary u (he i)) (fun i n => (he i n).symm) (hq _ hc) (.const _)⟩

/-! ## Strict epimorphism -/

lemma section_fil (f : Y →ₗ[ℂ] X) (v : FinFil V d) (hf : Function.Surjective f) :
    ∃ s : X →ₗ[ℂ] Y, (∀ x, f (s x) = x) ∧ ∀ n, ∀ x ∈ (V n).map f, s x ∈ V n := by
  obtain ⟨t, ht⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨D, hd⟩ := Split.exists_split v (LinearMap.ker f)
  have e : ∀ y, Split.pr D (LinearMap.ker f) (t (f y)) = Split.pr D (LinearMap.ker f) y := by
    intro y
    rw [← sub_eq_zero, ← map_sub]
    apply hd.right v
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun ht (f y))
  refine ⟨(Split.pr D (LinearMap.ker f)).comp t, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := hf x
    rw [LinearMap.comp_apply, e, eq_comm, ← sub_eq_zero, ← map_sub]
    exact hd.sub v y
  rintro n _ ⟨y, hy, rfl⟩
  rw [LinearMap.comp_apply, e]
  exact hd.preserves v hy

lemma Ramp.pull [FiniteDimensional ℂ Y] (h : Ramp S U F G)
    (f : Y →ₗ[ℂ] X) (v : FinFil V d) (hf : Function.Surjective f)
    (e : ∀ n, (V n).map f = U n) :
    Ramp S V (fun i => (F i).comap f) (fun i => (G i).comap f) := by
  obtain ⟨s, hs, hv⟩ := section_fil f v hf
  obtain ⟨L, hl, hr, hm⟩ := h
  refine ⟨fun i => 1 - s ∘ₗ (1 - L i) ∘ₗ f, Reg.of_apply fun y => ?_, fun i => ?_, fun i y hy => ?_⟩
  · exact (Reg.const y).sub ((((Reg.const 1).sub hl).apply (f y)).map s)
  · rw [sub_sub_cancel]
    intro n y hy
    apply hv
    rw [e]
    apply hr
    rw [← e]
    exact ⟨_, hy, rfl⟩
  · change f (y - s (f y - L i (f y))) ∈ G i
    rw [map_sub, hs, sub_sub_cancel]
    exact hm i _ hy

lemma Gradient.pull [FiniteDimensional ℂ Y] (h : Gradient S U A F)
    (f : Y →ₗ[ℂ] X) (v : FinFil V d) (hf : Function.Surjective f)
    (e : ∀ n, (V n).map f = U n) :
    Gradient S V (A.comap f) (fun i => (F i).comap f) :=
  ⟨h.1.pull f v hf e, h.2.pull f v hf e⟩

/-! ## Tensor -/

variable {B : Submodule ℂ Y}

def tuft (A : Submodule ℂ X) (B : Submodule ℂ Y) :=
  Submodule.map₂ (TensorProduct.mk ℂ X Y) A B

lemma tuft_le {D} :
    tuft A B ≤ D ↔ ∀ x ∈ A, ∀ y ∈ B, x ⊗ₜ[ℂ] y ∈ D :=
  Submodule.map₂_le

lemma tuft_mem {x y} (hx : x ∈ A) (hy : y ∈ B) : x ⊗ₜ[ℂ] y ∈ tuft A B :=
  tuft_le.mp le_rfl _ hx _ hy

lemma map_tuft {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y'] [Module ℂ X'] [Module ℂ Y']
    {A' : Submodule ℂ X'} {B' : Submodule ℂ Y'} {f : X →ₗ[ℂ] X'} {g : Y →ₗ[ℂ] Y'}
    (hf : ∀ x ∈ A, f x ∈ A') (hg : ∀ y ∈ B, g y ∈ B') :
    ∀ z ∈ tuft A B, TensorProduct.map f g z ∈ tuft A' B' := by
  change tuft A B ≤ (tuft A' B').comap _
  rw [tuft_le]
  intro x hx y hy
  rw [Submodule.mem_comap, TensorProduct.map_tmul]
  exact tuft_mem (hf x hx) (hg y hy)

lemma tuft_equiv {X' Y' : Type} [AddCommGroup X'] [AddCommGroup Y'] [Module ℂ X'] [Module ℂ Y']
    (e : X' ≃ₗ[ℂ] X) (f : Y' ≃ₗ[ℂ] Y) (z) :
    TensorProduct.map e.toLinearMap f.toLinearMap z ∈ tuft A B ↔
    z ∈ tuft (A.comap e.toLinearMap) (B.comap f.toLinearMap) := by
  refine ⟨fun hz => ?_, map_tuft (fun _ h => h) (fun _ h => h) z⟩
  have h : TensorProduct.map e.symm.toLinearMap f.symm.toLinearMap
      (TensorProduct.map e.toLinearMap f.toLinearMap z) = z :=
    (TensorProduct.congr e f).symm_apply_apply z
  rw [← h]
  apply map_tuft _ _ _ hz <;> simp

def total (U : ℕ → Submodule ℂ X) (V : ℕ → Submodule ℂ Y) (n : ℕ) :=
  ⨆ i, ⨆ j, ⨆ (_ : i+j = n), tuft (U i) (V j)

lemma total_le {n D} :
    total U V n ≤ D ↔ ∀ i j, i+j = n → ∀ x ∈ U i, ∀ y ∈ V j, x ⊗ₜ[ℂ] y ∈ D := by
  simp only [total, iSup_le_iff, tuft_le]

lemma total_mem {x y i j n} (hx : x ∈ U i) (hy : y ∈ V j) (e : i+j = n) :
    x ⊗ₜ[ℂ] y ∈ total U V n :=
  total_le.mp le_rfl _ _ e _ hx _ hy

lemma raises_tensor {L : Module.End ℂ X} {M : Module.End ℂ Y}
    (u : Antitone U) (hl : Raises U (1-L)) (hm : Raises V (1-M)) :
    Raises (total U V) (1 - TensorProduct.map L M) := by
  intro n
  change total U V n ≤ (total U V (n+1)).comap _
  rw [total_le]
  rintro i j rfl x hx y hy
  rw [Submodule.mem_comap, LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul,
    ← sub_add_sub_cancel (x ⊗ₜ[ℂ] y) (L x ⊗ₜ[ℂ] y), ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub]
  have h : L x ∈ U i := by
    rw [← sub_sub_cancel x (L x)]
    exact sub_mem hx (u (Nat.le_succ i) (hl i x hx))
  exact add_mem (total_mem (hl i x hx) hy (by omega)) (total_mem h (hm j y hy) (by omega))

variable {G₁ G₂ : I → Submodule ℂ Y} [FiniteDimensional ℂ Y]

lemma Ramp.tensor (f : Ramp S U F G) (g : Ramp S V G₁ G₂) (u : Antitone U) :
    Ramp S (total U V) (fun i => tuft (F i) (G₁ i)) (fun i => tuft (G i) (G₂ i)) := by
  obtain ⟨L, hL, hr, hl⟩ := f
  obtain ⟨M, hM, hs, hm⟩ := g
  exact ⟨fun i => TensorProduct.map (L i) (M i),
    (hL.map (TensorProduct.mapBilinear (RingHom.id ℂ) X Y X Y)).eval hM,
    fun i => raises_tensor u (hr i) (hs i), fun i => map_tuft (hl i) (hm i)⟩

lemma Gradient.tensor (f : Gradient S U A F) (g : Gradient S V B G₁) (u : Antitone U) :
    Gradient S (total U V) (tuft A B) (fun i => tuft (F i) (G₁ i)) :=
  ⟨f.1.tensor g.1 u, f.2.tensor g.2 u⟩

end BSD.P4.Polaris.Cart


/-! # Joint paths, pair flag and strictness -/

namespace BSD.P4.Polaris.Cart

open Common TruncPath CategoryTheory
open scoped TensorProduct

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {a x : X} {b y : Y} {o z : Z} {d e : ℕ}

/-- One leg of the joint map, tracking source points. -/
structure Leg (o : Z) (a : X) where
  f : C(Z, X)
  init : f o = a

def Leg.go (h : Leg o a) (hx : h.f z = x) (p : Arc o z) : Arc a x :=
  send h.f h.init hx p

variable (l : Leg o a) (r : Leg o b)
variable (R : Type) [CommRing R]

/-- The joint map on truncated paths: pull each path to both factors. -/
def joint (d e : ℕ) (hx : l.f z = x) (hy : r.f z = y) :
    P R (d+e) o z →ₗ[R] P R d a x ⊗[R] P R e b y :=
  TensorProduct.map (mapTo _ l.init hx) (mapTo _ r.init hy) ∘ₗ duplicate d e

lemma joint_cls (d e : ℕ) (hx : l.f z = x) (hy : r.f z = y) (p : Arc o z) :
    joint l r R d e hx hy (cls R _ p) =
      cls R d (l.go hx p) ⊗ₜ[R] cls R e (r.go hy p) := by
  rw [joint, LinearMap.comp_apply, duplicate_cls, TensorProduct.map_tmul, mapTo_cls, mapTo_cls]
  rfl

def base (d e : ℕ) :=
  joint l r ℂ d e l.init r.init

lemma base_one (d e : ℕ) : base l r d e 1 = 1 := by
  rw [base, ← cls_refl, joint_cls, Leg.go, Leg.go, send_refl, send_refl, cls_refl, cls_refl]
  rfl

lemma base_mul (d e : ℕ) (u v) :
    base l r d e (u * v) = base l r d e u * base l r d e v := by
  induction u with
  | cls p =>
    induction v with
    | cls q =>
      rw [base, show cls ℂ (d+e) p * cls ℂ (d+e) q = _ from comp_cls p q, joint_cls, joint_cls,
        joint_cls, Algebra.TensorProduct.tmul_mul_tmul]
      unfold Leg.go
      rw [send_trans l.f _ l.init, send_trans r.f _ r.init, ← comp_cls, ← comp_cls]
      rfl
    | _ => simp_all [mul_add, mul_smul_comm]
  | _ => simp_all [add_mul, smul_mul_assoc]

local notation "A" => P ℂ d a a
local notation "B" => P ℂ e b b

lemma mul_raises (g : Arc a a) :
    Raises length (1 - LinearMap.mul ℂ A (cls ℂ d g)) := by
  intro n x hx
  change x - cls ℂ d g * x ∈ length (n+1)
  rw [← neg_sub, ← sub_one_mul, Nat.add_comm]
  exact neg_mem (mul_length (cls_sub_one _) hx)

lemma mul_tensor (u : A) (v : B) (z) :
    (u ⊗ₜ[ℂ] v) * z = TensorProduct.map (LinearMap.mul ℂ A u) (LinearMap.mul ℂ B v) z := by
  induction z with
  | tmul => rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul]; rfl
  | _ => simp_all [mul_add]

variable (d e)

lemma base_filtered (n) :
    length n ≤ (total length length n).comap (base l r d e) := by
  induction n with
  | zero =>
    suffices ∀ z : A ⊗[ℂ] B, z ∈ total length length 0 from fun x _ => this _
    intro z
    induction z with
    | tmul => exact total_mem (i:=0) (j:=0) trivial trivial (zero_add 0)
    | add _ _ h k => exact add_mem h k
  | succ n ih =>
    rw [length_succ_le_iff]
    intro g u hu
    change base l r d e ((cls ℂ _ g - 1) * u) ∈ total length length (n+1)
    rw [base_mul, map_sub, base_one, sub_one_mul, base, joint_cls, mul_tensor, ← neg_sub]
    exact neg_mem (raises_tensor length_anti (mul_raises _) (mul_raises _) n _ (ih hu))

def ε : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map aug aug

lemma ε_tmul (u : A) (v : B) : ε d e (u ⊗ₜ[ℂ] v) = aug u * aug v := by
  rw [ε, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

lemma ε_base (u) : ε d e (base l r d e u) = aug u := by
  induction u <;> simp_all [base, joint_cls, ε_tmul]

def layer (n) := (length n).map (base l r d e)

variable {d e l r}

lemma layer_mul {u v n m} (hu : u ∈ layer d e l r n) (hv : v ∈ layer d e l r m) :
    u * v ∈ layer d e l r (n+m) := by
  obtain ⟨u, hu, rfl⟩ := hu; obtain ⟨v, hv, rfl⟩ := hv
  exact ⟨_, mul_length hu hv, base_mul ..⟩

lemma length_layer {T : Type} [TopologicalSpace T] {t : T} {m}
    (s : Function.Surjective (base l r d e)) (i : P ℂ m t t →ₐ[ℂ] A ⊗[ℂ] B)
    (h : ∀ u, ε d e (i u) = aug u) (n) :
    ∀ u ∈ length n, i u ∈ layer d e l r n := by
  induction n with
  | zero =>
    intro u _
    obtain ⟨v, hv⟩ := s (i u)
    exact ⟨_, trivial, hv⟩
  | succ n ih =>
    change length (n+1) ≤ (layer d e l r (n+1)).comap i.toLinearMap
    rw [length_succ_le_iff']
    intro u hu v hv
    change i (u * v) ∈ layer d e l r (n+1)
    rw [map_mul, Nat.add_comm]
    refine layer_mul ?_ (ih v hv)
    obtain ⟨w, hw⟩ := s (i u)
    refine ⟨w, show w ∈ length 1 from ?_, hw⟩
    rw [mem_length_one] at hu ⊢
    rw [← ε_base d e l r, hw, h, hu]

lemma base_strict (s : Function.Surjective (base l r d e)) (n) :
    (length n).map (base l r d e) = total length length n := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (base_filtered ..)) (total_le.mpr ?_)
  rintro i j rfl u hu v hv
  rw [show u ⊗ₜ[ℂ] v = (u ⊗ₜ[ℂ] 1) * (1 ⊗ₜ[ℂ] v) by rw [Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]]
  refine layer_mul
    (length_layer s Algebra.TensorProduct.includeLeft ?_ i u hu)
    (length_layer s Algebra.TensorProduct.includeRight ?_ j v hv)
  · intro u; rw [Algebra.TensorProduct.includeLeft_apply, ε_tmul, ← cls_refl, aug_cls, mul_one]
  · intro u; rw [Algebra.TensorProduct.includeRight_apply, ε_tmul, ← cls_refl, aug_cls, one_mul]

variable (l r)
variable (F : Flag d a) (G : Flag e b)

/-- Joint preimage flag. -/
def flag : Flag (d+e) o :=
  fun z => (tuft (F (l.f z)) (G (r.f z))).comap (joint l r ℂ d e rfl rfl)

lemma flag_at (hx : l.f z = x) (hy : r.f z = y) :
    flag l r F G z = (tuft (F x) (G y)).comap (joint l r ℂ d e hx hy) := by
  subst x y; rfl

lemma flag_base : flag l r F G o = (tuft (F a) (G b)).comap (base l r d e) :=
  flag_at l r F G l.init r.init

lemma joint_append (p : Arc o z) (u) :
    joint l r ℂ d e rfl rfl (append p u) =
      TensorProduct.map (append (l.go rfl p)).toLinearMap (append (r.go rfl p)).toLinearMap
        (base l r d e u) := by
  induction u with
  | cls =>
    rw [append_cls, base, joint_cls, joint_cls, TensorProduct.map_tmul]
    simp only [Leg.go, LinearEquiv.coe_coe, append_cls]
    rw [send_trans _ _ l.init, send_trans _ _ r.init]
  | _ => simp_all

lemma flag_view (p : Arc o z) :
    (flag l r F G).view p =
      (tuft (F.view (l.go rfl p)) (G.view (r.go rfl p))).comap (base l r d e) := by
  ext u
  change joint l r ℂ d e rfl rfl (append p u) ∈ tuft (F _) (G _) ↔ _
  rw [joint_append, tuft_equiv]
  rfl

variable {I : Type} {S : Subalgebra ℂ (I → ℂ)}

lemma flag_gradient [FiniteDimensional ℂ (P ℂ (d+e) o o)] [FiniteDimensional ℂ B]
    (s : Function.Surjective (base l r d e)) {π : I → Z} (p : ∀ i, Arc o (π i))
    (hf : Gradient S length (F a) (fun i => F.view (l.go rfl (p i))))
    (hg : Gradient S length (G b) (fun i => G.view (r.go rfl (p i)))) :
    Gradient S length (flag l r F G o) (fun i => (flag l r F G).view (p i)) := by
  simp only [flag_view, flag_base]
  exact (hf.tensor hg length_anti).pull _ ⟨length_anti, rfl, length_end⟩ s (base_strict s)

def Leg.travel (p : Family o) : Family a :=
  ⟨l.f ∘ p.x, fun z => l.go rfl (p.q z)⟩

lemma Leg.travel_flat {p : Family o} {D} (hp : p.Flat D) : (l.travel p).Flat D := by
  obtain ⟨h, hp⟩ := hp
  refine ⟨l.f.continuous.comp_continuousOn h, fun v w q => ?_⟩
  change (send _ l.init rfl (p.q v)).trans _ = send _ l.init rfl (p.q w)
  erw [← hp v w q, send_trans l.f l.init rfl, send_rfl]
  erw [← Path.Homotopic.Quotient.map_comp]
  rfl

/-! ## Finite test paths -/

variable (d e)

def vector (p : Arc a a) (q : Arc b b) : A ⊗[ℂ] B :=
  cls ℂ d p ⊗ₜ[ℂ] cls ℂ e q

lemma span_vector :
    Submodule.span ℂ {z : A ⊗[ℂ] B | ∃ p q, vector d e p q = z} = ⊤ := by
  have h : tuft ⊤ ⊤ ≤ Submodule.span ℂ {z : A ⊗[ℂ] B | ∃ p q, vector d e p q = z} := by
    rw [← span_cls (d := d), ← span_cls (d := e), tuft, Submodule.map₂_span_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    exact ⟨p, q, rfl⟩
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨u, v, rfl⟩
  exact h (tuft_mem trivial trivial)

def Leg.loop : Loop o →* Loop a where
  toFun g := l.go l.init g
  map_one' := send_refl ..
  map_mul' _ _ := send_trans _ _ l.init ..

def both := l.loop.prod r.loop

def Together : Prop := Function.Surjective (both l r)

lemma together_base (h : Together l r) : Function.Surjective (base l r d e) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_vector, Submodule.span_le]
  rintro _ ⟨p, q, rfl⟩
  obtain ⟨g, hg⟩ := h (Loop.arc.symm p, Loop.arc.symm q)
  have hp : l.go l.init (Loop.arc g) = p := congrArg Prod.fst hg
  have hq : r.go r.init (Loop.arc g) = q := congrArg Prod.snd hg
  exact ⟨_, (joint_cls l r ℂ d e _ _ (Loop.arc g)).trans (by rw [hp, hq]; rfl)⟩

def prepend (u : Arc a x) {T : Type} (p : T → Arc a a) : Option T → Arc a x
  | none => u
  | some i => (p i).trans u

lemma Leg.go_diff (hx : l.f z = x) {T : Type} (w : Option T → Arc o z) (u : Arc a x)
    (p : T → Arc a a) (h : ∀ i, l.go hx (w i) = prepend u p i) (i) :
    l.go l.init ((w (some i)).trans (w none).symm) = p i := by
  rw [Leg.go, send_trans _ _ hx, send_symm, ← Leg.go, ← Leg.go, h, h, prepend, prepend,
    Path.Homotopic.Quotient.trans_assoc]
  simp

-- Joint π₁-surjectivity as in PathMark.Whole.funnel.
lemma together_of (hx : l.f z = x) (hy : r.f z = y)
    {S : Set (Loop a × Loop b)} (h : Subgroup.closure S = ⊤)
    (w : Option S → Arc o z) (u : Arc a x) (v : Arc b y)
    (hu : ∀ i, l.go hx (w i) = prepend u (fun j => Loop.arc j.1.1) i)
    (hv : ∀ i, r.go hy (w i) = prepend v (fun j => Loop.arc j.1.2) i) :
    Together l r := by
  suffices ⊤ ≤ (both l r).range from fun g => this (Subgroup.mem_top _)
  rw [← h, Subgroup.closure_le]
  intro g hg
  let i : S := ⟨g, hg⟩
  exact ⟨Loop.arc.symm ((w (some i)).trans (w none).symm),
    Prod.ext (l.go_diff hx w u _ hu i) (r.go_diff hy w v _ hv i)⟩

lemma Leg.go_smul (hx : l.f z = x) (w : Arc o z) (g : Loop o) :
    l.go hx (g • w) = l.loop g • l.go hx w :=
  send_trans l.f _ l.init hx (Loop.arc g) w

lemma together_arc (h : Together l r) (hx : l.f z = x) (hy : r.f z = y)
    (w : Arc o z) (u : Arc a x) (v : Arc b y) :
    ∃ p, l.go hx p = u ∧ r.go hy p = v := by
  obtain ⟨g, rfl⟩ := transitive (l.go hx w) u
  obtain ⟨k, rfl⟩ := transitive (r.go hy w) v
  obtain ⟨f, hf⟩ := h (g, k)
  have hg : l.loop f = g := congrArg Prod.fst hf
  have hk : r.loop f = k := congrArg Prod.snd hf
  exact ⟨f • w, by rw [Leg.go_smul, hg], by rw [Leg.go_smul, hk]⟩

end BSD.P4.Polaris.Cart

end OAI.NumberTheory.BirchSwinnertonDyer
