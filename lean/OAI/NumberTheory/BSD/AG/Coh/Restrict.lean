module

public import OAI.NumberTheory.BSD.AG.Coh.Compare
public import OAI.NumberTheory.BSD.AG.Space.OpenMap
public import OAI.NumberTheory.BSD.AG.QC.Cloud

/-!
# Cohomology under restriction

Mayer–Vietoris in terms of open immersions and pullback, including
the specialization to opens and the chosen pullback.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Sh
open Function

variable {X Y Z W : Space} {M : Sh X} {N : Sh Y} {P : Sh Z} {Q : Sh W}
  {f : Hom Y X} {g : Hom Z X} {i : Hom W Y} {j : Hom W Z}

theorem H_subsingleton (h : ∀ x, Subsingleton (M.stalk x)) (n : ℕ) :
    Subsingleton (M.H n) := by
  have hid : Sh.id M = 0 := Map.ext fun x _ ↦ (h x).elim _ _
  have hv (a : M.H n) : a = 0 := by rw [← Map.id_H a, hid, Map.zero_H]; rfl
  exact ⟨fun a b ↦ (hv a).trans (hv b).symm⟩

theorem H_of_empty (he : ∀ _ : Point X, False) (n : ℕ) : Subsingleton (M.H n) :=
  H_subsingleton (fun x ↦ (he x).elim) n

@[simp]
theorem Map.cast_H {f' : Hom Y X} (a : Map f M N) (h : f = f') {n} (x : M.H n) :
    (a.cast h).H n x = a.H n x := by subst h; rfl

private theorem pull_inverse {a : Map f M N} (ha : a.IsPull) (hf : f.IsIso) :
    ∃ b : Map hf.inv N M, b.IsPull ∧ ∀ n, LeftInverse (b.H n) (a.H n) := by
  obtain ⟨b,hb⟩ := (ha.unique hf.inv ((Sh.id M).cast hf.comp_inv.symm)).exists
  refine ⟨b,(ha.comp_iff b).mp ?_,fun n x ↦ ?_⟩
  · rw [hb]
    exact Map.isPull_id.congr hf.comp_inv.symm (by simp)
  · rw [← Map.comp_H, hb, Map.cast_H, Map.id_H]

theorem Map.IsPull.H_iso {a : Map f M N} (ha : a.IsPull) (hf : f.IsIso) (n : ℕ) :
    Function.Bijective (a.H n) := by
  obtain ⟨b,hb,h⟩ := pull_inverse ha hf
  obtain ⟨c,-,hc⟩ := pull_inverse hb hf.isIso_inv
  exact ⟨(h n).injective,fun y ↦ ⟨b.H n y,(hc n).injective (h n _)⟩⟩

namespace MV
variable {a : Map f M N} {b : Map g M P} {c : Map i N Q} {d : Map j P Q}

private theorem bij {a : Map f M N} (ha : a.IsPull) (hf : f.IsOpenImmersion) :
    a.Bijective :=
  (Map.isPull_iff_bijective hf.bijective_germ).mp ha

theorem of_cart (cart : Cart i j f g) (hf : f.IsOpenImmersion) (hg : g.IsOpenImmersion)
    (cov : ∀ x, x ∈ Set.range f.point ∨ x ∈ Set.range g.point)
    (ha : a.IsPull) (hb : b.IsPull) (hc : c.IsPull) (hd : d.IsPull)
    (comm : ∀ s, c.act (a.act s) = d.act (b.act s)) :
    MV a b c d := by
  have hi := cart.isOpenImmersion hg
  have hj := cart.flip.isOpenImmersion hf
  refine ⟨⟨cart.comm,comm⟩,hf.isOpenEmbedding,hg.isOpenEmbedding,
    hi.isOpenEmbedding,hj.isOpenEmbedding,cov,?_,bij ha hf,bij hb hg,bij hc hi,bij hd hj⟩
  intro y z e
  have hy : y ∈ Set.range i.point := by rw [cart.range_point]; exact ⟨z,e.symm⟩
  obtain ⟨w,rfl⟩ := hy
  exact ⟨w,rfl,hg.injective_point (by rw [← e, ← Hom.point_comp, ← cart.comm]; rfl)⟩

variable (s : MV a b c d) {n : ℕ}
include s

theorem inj_iff : Injective (pairH a b (n+1)) ↔ Surjective (diffH c d n) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h y
    exact (s.les.exact₃ n y).mp (h _ ((s.les.exact₁ n).apply_apply_eq_zero y))
  · intro h x hx
    obtain ⟨y,rfl⟩ := (s.les.exact₁ n x).mp hx
    exact (s.les.exact₃ n y).mpr (h y)

theorem inj_of_van (h : Subsingleton (Q.H n)) : Injective (pairH a b (n+1)) :=
  s.inj_iff.mpr fun _ ↦ ⟨0,h.elim _ _⟩

theorem van (hN : Subsingleton (N.H (n+1))) (hP : Subsingleton (P.H (n+1)))
    (hQ : Subsingleton (Q.H n)) : Subsingleton (M.H (n+1)) :=
  (s.inj_of_van hQ).subsingleton

theorem acyclic_iff (hN : N.Acyclic) (hP : P.Acyclic) (hQ : Q.Acyclic) :
    M.Acyclic ↔ Surjective (diffH c d 0) := by
  rw [← s.inj_iff]
  refine ⟨fun h _ _ _ ↦ (h 0).elim _ _, ?_⟩
  intro h n
  have := hN n
  have := hP n
  cases n with
  | zero => exact h.subsingleton
  | succ n => exact (s.inj_of_van (hQ n)).subsingleton

end MV

section Opens
variable {U V : Open X}

theorem MV.of_open (cov : ∀ x, x ∈ U ∨ x ∈ V)
    {N : Sh U.space} {P : Sh V.space} {Q : Sh (U ⊓ V).space}
    {a : Map U.incl M N} {b : Map V.incl M P}
    {c : Map (Open.map inf_le_left) N Q} {d : Map (Open.map inf_le_right) P Q}
    (ha : a.IsPull) (hb : b.IsPull) (hc : c.IsPull) (hd : d.IsPull)
    (comm : c.comp a = d.comp b) : MV a b c d :=
  MV.of_cart (U.cart_inf V) U.isOpenImmersion_incl V.isOpenImmersion_incl
    (by rwa [Open.range_incl, Open.range_incl]) ha hb hc hd (congrFun (congrArg Map.act comm))

/-- Restriction between chosen pullbacks on two opens. -/
def cres (M : Sh X) (h : U ≤ V) :
    Map (Open.map h) (M.pull V.incl) (M.pull U.incl) :=
  (M.isPull V.incl).desc _ (M.toPull U.incl)

theorem cres_comp (M : Sh X) (h : U ≤ V) :
    (M.cres h).comp (M.toPull V.incl) = M.toPull U.incl :=
  (M.isPull V.incl).desc_comp _ _

theorem cres_isPull (M : Sh X) (h : U ≤ V) : (M.cres h).IsPull :=
  ((M.isPull V.incl).comp_iff _).mp (by rw [cres_comp]; exact M.isPull _)

theorem cres_act (M : Sh X) (h : U ≤ V) (s) :
    (M.cres h).act ((M.toPull V.incl).act s) = (M.toPull U.incl).act s :=
  congrFun (congrArg Map.act (M.cres_comp h)) s

theorem cres_H (M : Sh X) (h : U ≤ V) (n) (x) :
    (M.cres h).H n ((M.toPull V.incl).H n x) = (M.toPull U.incl).H n x := by
  rw [← Map.comp_H, cres_comp]

theorem mv (M : Sh X) (cov : ∀ x, x ∈ U ∨ x ∈ V) :
    MV (M.toPull U.incl) (M.toPull V.incl)
      (M.cres (inf_le_left (a := U) (b := V))) (M.cres inf_le_right) :=
  MV.of_open cov (M.isPull _) (M.isPull _) (M.cres_isPull _) (M.cres_isPull _)
    ((M.cres_comp (inf_le_left (a := U) (b := V))).trans (M.cres_comp inf_le_right).symm)

theorem cres_natural (h : U ≤ V) {φ : Map f M N}
    {ρ : Map (f.restrict U) (M.pull U.incl) (N.pull (f.pre U).incl)}
    {σ : Map (f.restrict V) (M.pull V.incl) (N.pull (f.pre V).incl)}
    (hρ : Square (M.toPull U.incl) φ ρ (N.toPull (f.pre U).incl))
    (hσ : Square (M.toPull V.incl) φ σ (N.toPull (f.pre V).incl)) :
    Square (M.cres h) σ ρ (N.cres (show f.pre U ≤ f.pre V from fun _ hx ↦ h hx)) := by
  refine ⟨rfl,?_⟩
  apply (M.isPull V.incl).cancel_act
    (u := ρ.comp (M.cres h)) (v := (N.cres _).comp σ) rfl
  intro s
  rw [Map.comp_act, cres_act, hρ.comm, Map.comp_act, hσ.comm, cres_act]

/-- If a class dies on an open, it dies on any map landing there. -/
theorem zero_of_lands {n} {x : M.H n} (hx : (M.toPull U.incl).H n x = 0)
    (φ : Map f M N) (h : ∀ y, f.point y ∈ U) : φ.H n x = 0 := by
  obtain ⟨ρ,hρ⟩ := ((M.isPull U.incl).unique (U.lift f h) φ).exists
  rw [← hρ, Map.comp_H, hx, map_zero]

end Opens

end OAI.NumberTheory.BSD.AG.Sh
