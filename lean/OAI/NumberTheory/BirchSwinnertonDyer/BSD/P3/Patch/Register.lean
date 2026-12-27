module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.MatrixTensor

/-!
# Kernel columns on sections

Transfer along one-sided or two-sided comparisons transporting
the window actions (`Lamp`). We can compare the equations one axis
at a time. In a tensor, at any axis only one side can contribute
to the grid, so equations give the separate copy conditions in the
corresponding matrix direction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch

open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat P2 QSlot
open scoped SharedCat.Cut

universe v
variable {I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {T U V : Type}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R : Type*} [Category.{v} P] [Category.{v} Q] [Category.{v} R]
variable [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {N : Net I T} {M : Net J U} {L : Net K V}
variable {F : Obj P ⥤ Obj R} {μ : BiAdd (Obj P) (Obj Q) (Obj R)}
variable {σ : TMap T V} {τ : TMap₂ T U V}


section

variable {W : Type} {s : Type} [Fintype s] [DecidableEq s] {p q : Period}

structure PeriodMap (p q : Period) where
  val : p.A →+* q.A
  loc : p.L →+* q.L
  map_z : val p.z = q.z
  comm (x) : loc (p.incl x) = q.incl (val x)

def PeriodMap.id (p) : PeriodMap p p :=
  ⟨.id _, .id _, rfl, fun _ => rfl⟩

namespace Grid

def ProbeAt (D : Grid W p s) (i : W) (n : ℕ) (H : Matrix s s p.A) : Prop :=
  ∀ a b, p.incl (H a b) = (p.incl p.z) ^ n * ((D i)⁻¹).val a b

variable {D : Grid W p s} {l : W → ℕ} {H : W → Matrix s s p.A}

theorem probe_iff : D.Probe l H ↔ ∀ i, D.ProbeAt i (l i) (H i) :=
  forall_congr' fun _ => Matrix.ext_iff.symm

variable {i : W}

theorem probeAt_one (h : D i = 1) : D.ProbeAt i 0 1 := by
  intro a b
  simp [h, Matrix.one_apply, apply_ite p.incl]

theorem ProbeAt.extend [Finite W] {n H} (h : D.ProbeAt i n H) :
    ∃ l H', D.Probe l H' ∧ l i = n ∧ H' i = H := by
  classical
  obtain ⟨l,H',h'⟩ := D.probe
  refine ⟨Function.update l i n, Function.update H' i H, probe_iff.mpr ?_, by simp, by simp⟩
  intro j
  by_cases e : j = i
  · subst j; simpa
  · simpa [e] using probe_iff.mp h' j

end Grid
end

variable {s t u : Type} [Fintype s] [Fintype t] [Fintype u]
variable [DecidableEq s] [DecidableEq t] [DecidableEq u]
variable {D : Grid I N.P s} {k : I → ℕ}
variable {E : Grid J M.P t} {l : J → ℕ}
variable {G : Grid K L.P u} {m : K → ℕ}
variable {X' : Sh I T (Obj P)} {Y' : Sh J U (Obj Q)} {Z' : Sh K V (Obj R)}
variable {α : Skylight N X} {α' : Skylight N X'}
variable {β : Skylight M Y} {β' : Skylight M Y'}
variable {γ : Skylight L Z} {γ' : Skylight L Z'}
variable {d x : T} {d' y : U} {d'' z : V}

namespace Skylight
omit [LinearOrder I]

variable (α)

abbrev readout (x) (i) (n : ℕ) (a : N.P.A) :=
  (Γmap (α.require i n a)).app x

def Scan (x) {W : Obj P} (b : s → (W ⟶ (Γ X).obj x)) (i : I) (N₀ : ℕ)
    (H : Matrix s s N.P.A) : Prop :=
  ∀ a, ∑ j, b j ≫ α.readout x i N₀ (H a j) = 0

theorem readout_zero (x) (i) (n : ℕ) :
    α.readout x i n 0 = 0 := by
  change (sections I _).map ((α.require i n 0).app x) = _
  have z : α.require i n 0 = 0 := by
    have e : towerLevel n (α.op i 0) = 0 := by simp [towerLevel]
    rw [require, e, comp_zero]
  rw [z]
  exact (sections I _).map_zero _ _


omit [DecidableEq s] in
theorem scan_zero (x) {W : Obj P} (b : s → (W ⟶ (Γ X).obj x)) (i)
    (H : Matrix s s N.P.A) : α.Scan x b i 0 H := by
  have z := (killed X (List.mem_singleton_self (0 • N.c i))).eq_zero (𝟙 x) (by simp)
  rw [CategoryTheory.Functor.map_id] at z
  have z' := (sections I _).map_isZero (IsZero.iff_id_eq_zero _ |>.mpr z)
  exact fun _ => z'.eq_of_tgt _ _

end Skylight


namespace Splice
omit [LinearOrder I]

variable (η : Splice α α' D) (hk : D.Clears k) (hx : d + (N.cost k).val = x)

def column (hk : D.Clears k) (hx : d + (N.cost k).val = x) (a : s) :=
  (η.out k hk a).Γ.app d x hx.le

theorem column_kernel {l H} (hp : D.Probe l H) :
    MatrixKernel (η.column hk hx)
      (fun ia : I × s => fun j =>
        α.readout x ia.1 (k ia.1 + l ia.1) (H ia.1 ia.2 j)) :=
  (η.kernel hk hp hx).map (sections I (Obj P))

theorem column_detects : Detects (η.column hk hx) :=
  let ⟨_,_,hp⟩ := D.probe
  (η.column_kernel hk hx hp).detects

variable {W : Obj P} {b : s → (W ⟶ (Γ X).obj x)}

theorem scan (hb : InColumn (η.column hk hx) b)
    {i n H} (hp : D.ProbeAt i n H) : α.Scan x b i (k i + n) H := by
  obtain ⟨l,H', h', rfl, rfl⟩ := hp.extend
  exact fun a => ((η.column_kernel hk hx h').inColumn _).mp hb (i,a)

theorem of_scan
    (h : ∀ i, ∃ n H, D.ProbeAt i n H ∧ α.Scan x b i (k i + n) H) :
    InColumn (η.column hk hx) b := by
  choose l H hp hs using h
  exact ((η.column_kernel hk hx (Grid.probe_iff.mpr hp)).inColumn _).mpr
    (fun ⟨i,a⟩ => hs i a)

end Splice

section Txn

variable {G : Grid K L.P s} {S : Txn F σ X Z} {e : I ↪ K}
variable {W : Obj R} {ρ : PeriodMap N.P L.P}

omit [DecidableEq s] in
private theorem Lamp.scan (h : Lamp α γ e ρ.val S)
    {b : s → (W ⟶ F.obj ((Γ X).obj x))}
    {c : s → (W ⟶ (Γ Z).obj (σ x))}
    (he : ∀ a, c a = b a ≫ (S.app x).hom)
    (i n) (H : Matrix s s N.P.A) :
    γ.Scan (σ x) c (e i) n (H.map ρ.val) ↔
      ∀ a, ∑ j, b j ≫ F.map (α.readout x i n (H a j)) = 0 := by
  obtain ⟨D, d, d'⟩ := h i n
  have key (a) :
      F.map (α.readout x i n a) ≫ (D.app x).hom =
        (S.app x).hom ≫ γ.readout (σ x) (e i) n (ρ.val a) := by
    simp [Skylight.readout, Skylight.require, d' a x, d.comm_assoc]
  refine forall_congr' fun a => ?_
  symm
  rw [← cancel_mono (D.app x).hom]
  simp [he, Preadditive.sum_comp, key]

/-- Transfer along one comparison, provided the inverse matrices
agree and the extra axes have trivial grids and clearances. -/
theorem Lamp.register [F.Additive] [PreservesFiniteLimits F]
    {φ} (h : Lamp α γ e φ S) (eq : φ = ⇑ρ.val)
    (η : Splice α α' D) (ζ : Splice γ γ' G)
    (hk : D.Clears k) (hm : G.Clears m)
    (inv : ∀ i, ((G (e i))⁻¹).val = ((D i)⁻¹).val.map ρ.loc)
    (cost : ∀ i, m (e i) = k i)
    (extra : ∀ p, p ∉ Set.range e → G p = 1 ∧ m p = 0)
    (hx : d + (N.cost k).val = x) (hz : d'' + (L.cost m).val = σ x) :
    ∃ δ : F.obj ((Γ X').obj d) ≅ (Γ Z').obj d'',
      ∀ a, δ.hom ≫ ζ.column hm hz a =
        F.map (η.column hk hx a) ≫ (S.app x).hom := by
  subst φ
  obtain ⟨n,H,hp⟩ := D.probe
  have hp' (i) : G.ProbeAt (e i) (n i) ((H i).map ρ.val) := by
    intro a b
    rw [Matrix.map_apply, ← ρ.comm, Grid.probe_iff.mp hp i a b]
    simp [ρ.comm, ρ.map_z, inv]
  have kc := (η.column_kernel hk hx hp).map F
  refine Detects.iso kc.detects (ζ.column_detects hm hz) (.refl _) (S.app x) (fun b c he => ?_)
  rw [kc.inColumn]
  constructor
  · intro hb
    refine ζ.of_scan hm hz fun p => ?_
    by_cases hex : p ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hex
      refine ⟨_,_,hp' i, ?_⟩
      rw [cost]
      exact (h.scan he _ _ _).mpr (fun a => hb (i,a))
    · obtain ⟨one, zero⟩ := extra p hex
      exact ⟨_,_,Grid.probeAt_one one, by rw [zero]; exact γ.scan_zero _ _ _ _⟩
  · rintro hc ⟨i,a⟩
    have sc := ζ.scan hm hz hc (hp' i)
    rw [cost] at sc
    exact (h.scan he _ _ _).mp sc a

end Txn

section Stack

variable {ρ : PeriodMap N.P L.P} {e : I ↪ K} {W : Obj R}
variable {S : Stack μ τ X Y Z}

/-- Agreement of (inverse) grids over one side of a stack. -/
structure ColumnSide {r r' : Period} (D : Grid I r s) (G : Grid K r' u) (k : I → ℕ) (m : K → ℕ)
    (ρ : PeriodMap r r') (e : I ↪ K) (θ : s × t ≃ u) : Prop where
  cost (i) : m (e i) = k i
  inv (i a b j l) :
    ((G (e i))⁻¹).val (θ (a,b)) (θ (j,l)) =
      if b = l then ρ.loc (((D i)⁻¹).val a j) else 0

private theorem Lamp₂.scan (h : Lamp₂ α γ e ρ.val S)
    {θ : s × t ≃ u} (side : ColumnSide D G k m ρ e θ)
    {p : s × t → (W ⟶ μ.obj ((Γ X).obj x) ((Γ Y).obj y))}
    {c : u → (W ⟶ (Γ Z).obj (τ x y))}
    (he : ∀ a, c (θ a) = p a ≫ (S.app x y).hom)
    {i n H} (hp : D.ProbeAt i n H) :
    ∃ H', G.ProbeAt (e i) n H' ∧
      (γ.Scan (τ x y) c (e i) (m (e i) + n) H' ↔
        ∀ a b, ∑ j, p (j,b) ≫ μ.map (α.readout x i (k i + n) (H a j)) (𝟙 _) = 0) := by
  let H' : Matrix u u L.P.A := Matrix.of fun a j =>
    if (θ.symm a).2 = (θ.symm j).2 then ρ.val (H (θ.symm a).1 (θ.symm j).1) else 0
  have form (a b j l) :
      H' (θ (a,b)) (θ (j,l)) = if b = l then ρ.val (H a j) else 0 := by simp [H']
  refine ⟨H', ?_, ?_⟩
  · intro a j
    obtain ⟨⟨a,b⟩,rfl⟩ := θ.surjective a
    obtain ⟨⟨j,l⟩,rfl⟩ := θ.surjective j
    rw [side.inv, form]
    split
    · rw [← ρ.comm, hp a j]
      simp [ρ.comm, ρ.map_z]
    · simp
  rw [side.cost]
  let n' := k i + n
  obtain ⟨D', d, d'⟩ := h i n'
  have key (a) :
      μ.map (α.readout x i n' a) (𝟙 _) ≫ (D'.app x y).hom =
        (S.app x y).hom ≫ γ.readout (τ x y) (e i) n' (ρ.val a) := by
    have h₁ := d x y
    have h₂ := d' a x y
    simp at h₁ h₂
    simp [Skylight.readout, Skylight.require]
    rw [← Category.id_comp (𝟙 _), μ.map_comp, Category.assoc,
      h₂, ← Category.assoc, h₁, Category.assoc]
  rw [Skylight.Scan, ← θ.forall_congr_right, Prod.forall]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [← θ.sum_comp, Fintype.sum_prod_type]
  symm
  rw [← cancel_mono (D'.app x y).hom, zero_comp, Preadditive.sum_comp]
  refine Iff.of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun j _ => ?_))
  rw [Fintype.sum_eq_single b]
  · rw [he, form, _root_.ite_eq_left rfl, Category.assoc, key, Category.assoc]
  · intro l hl; rw [form, _root_.ite_eq_right (Ne.symm hl), γ.readout_zero, comp_zero]

/-- Transfer along a stack comparison. -/
theorem Lamp₂.register
    [∀ y, PreservesFiniteLimits (μ.right y)]
    [PreservesFiniteLimits (μ.left ((Γ X').obj d))]
    {φ} (h : Lamp₂ α γ e φ S) (eq : φ = ⇑ρ.val)
    {ρ' : PeriodMap M.P L.P} {f : J ↪ K} {ψ}
    (h' : Lamp₂ β γ f ψ S.flip) (eq' : ψ = ⇑ρ'.val)
    (η : Splice α α' D) (η' : Splice β β' E) (ζ : Splice γ γ' G)
    (hk : D.Clears k) (hl : E.Clears l) (hm : G.Clears m) (θ : s × t ≃ u)
    (side : ColumnSide D G k m ρ e θ)
    (side' : ColumnSide E G l m ρ' f ((Equiv.prodComm _ _).trans θ))
    (extra : ∀ p, p ∉ Set.range e → p ∉ Set.range f → G p = 1 ∧ m p = 0)
    (hx : d + (N.cost k).val = x) (hy : d' + (M.cost l).val = y)
    (hz : d'' + (L.cost m).val = τ x y) :
    ∃ δ : μ.obj ((Γ X').obj d) ((Γ Y').obj d') ≅ (Γ Z').obj d'',
      ∀ a b, δ.hom ≫ ζ.column hm hz (θ (a,b)) =
        μ.map (η.column hk hx a) (η'.column hl hy b) ≫ (S.app x y).hom := by
  subst φ ψ
  obtain ⟨n,H,hp⟩ := D.probe
  obtain ⟨n',H',hp'⟩ := E.probe
  have kc := η.column_kernel hk hx hp
  have kc' := η'.column_kernel hl hy hp'
  refine (Detects.iso (kc.detects_tensor kc' μ) (ζ.column_detects hm hz)
    θ (S.app x y) ?_).imp fun _ hi a b => hi (a,b)
  intro W p c he
  rw [kc.inColumn_tensor kc' μ]
  have left i := h.scan side he (Grid.probe_iff.mp hp i)
  have right j := h'.scan side' (x := y) (y := x)
    (p := fun a => p a.swap) (c := c) (fun a => he a.swap)
    (Grid.probe_iff.mp hp' j)
  constructor
  · rintro ⟨hl,hr⟩
    refine ζ.of_scan hm hz fun q => ?_
    by_cases k : q ∈ Set.range e
    · obtain ⟨i,rfl⟩ := k
      obtain ⟨_,hp₁,E⟩ := left i
      exact ⟨_,_,hp₁,E.mpr (fun a => hl (i,a))⟩
    by_cases l : q ∈ Set.range f
    · obtain ⟨j,rfl⟩ := l
      obtain ⟨_,hp₁,E⟩ := right j
      exact ⟨_,_,hp₁,E.mpr (fun b => hr (j,b))⟩
    obtain ⟨one, zero⟩ := extra q k l
    exact ⟨_,_,Grid.probeAt_one one, by rw [zero]; exact γ.scan_zero _ _ _ _⟩
  · intro hc
    constructor
    · rintro ⟨i,a⟩
      obtain ⟨_,hp₁,E⟩ := left i
      exact E.mp (ζ.scan hm hz hc hp₁) a
    · rintro ⟨j,b⟩
      obtain ⟨_,hp₁,E⟩ := right j
      exact E.mp (ζ.scan hm hz hc hp₁) b

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
