module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gale

/-! # From column to row transport, with uniform denominators -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gale

open Module Filter P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Preadditive

section
variable {C : Type*} [Category* C] [Preadditive C]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

private lemma traverse {X Y Z : T ⥤ C} {d : T} (t : Sat Y X d) (hd : 0 ≤ d)
    (n m : ℕ) {κ : Type*} [Fintype κ]
    (l : κ → (Z ⟶ X)) (r : κ → (Z ⟶ Y))
    (pick : κ → (Y ⟶ Z)) (a : X ⟶ Z) (b : Y ⟶ Z)
    (span : ∑ i, pick i ≫ r i = n • 𝟙 _)
    (pair : ∀ i, l i ≫ a = r i ≫ b)
    (move : ∀ i, m • t.prepend (r i) = m • (Sat.ofNat (l i)).relax hd) :
    (n*m) • t.append a = (n*m) • (Sat.ofNat b).relax hd := by
  refine Sat.ext fun x y e => ?_
  rw [Sat.nsmul_app, Sat.nsmul_app, mul_smul, mul_smul]
  have h := NatTrans.congr_app span x
  rw [NatTrans.app_sum, NatTrans.app_nsmul, NatTrans.id_app] at h
  have hs (f : Y.obj x ⟶ Z.obj y) : n • f = (∑ i, (pick i ≫ r i).app x) ≫ f := by
    rw [h, nsmul_comp, Category.id_comp]
  rw [hs, hs, sum_comp, sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [NatTrans.comp_app, Category.assoc, Category.assoc]
  congr 1
  have hmove := congrArg (fun f => f.app x y e) (move i)
  have he := NatTrans.congr_app (pair i) x
  simp only [Sat.nsmul_app, Sat.relax_app, Sat.prepend_app,
    Sat.append_app, Sat.ofNat_app, NatTrans.comp_app] at hmove he ⊢
  rw [comp_nsmul, ← Category.assoc, ← nsmul_comp, hmove, nsmul_comp, Category.assoc,
    a.naturality, ← Category.assoc, he, Category.assoc, comp_nsmul]

end

private lemma rescale_basis {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    (l : Dual K V) (d : Basis κ K V) :
    ∃ e : Basis κ K V, ∀ j, ∃ n : ℕ, l (e j) = n := by
  classical
  let s (k : K) : Kˣ := if h : k = 0 then 1 else (Units.mk0 k h)⁻¹
  refine ⟨d.unitsSMul (fun j => s (l (d j))), fun j => ?_⟩
  rw [Basis.unitsSMul_apply, Units.smul_def, map_smul, smul_eq_mul]
  by_cases h : l (d j) = 0
  · exact ⟨0, by rw [h,mul_zero,Nat.cast_zero]⟩
  · exact ⟨1, by simp [s,h]⟩

variable {A : Primary} {x y : Gale} {E : Cut Seam}
variable {p : Nat.Primes}

lemma WindRows.mono {l : Dual ℚ_[p] (A.dR p)} {n m : ℕ}
    (h : WindRows A x y E l n) (le : n ≤ m) :
    WindRows A x y E l m := by
  intro R _ I _ _ S i j P ps w u v hu hv bg
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' le
  unfold Wind.RowEq
  rw [pow_add, mul_smul, mul_smul]
  exact congrArg (_ • ·) (h w hu hv bg)

lemma of_windCols
    (h : ∀ z : A.dR p, ∀ u v,
      x.Col A z (Brume.ofMist p ∘ u) →
      y.Col A z (Brume.ofMist p ∘ v) →
      ∀ᶠ k in atTop, WindCols A x y E (Brume.ofMist p ∘ u) (Brume.ofMist p ∘ v) k)
    (l : Dual ℚ_[p] (A.dR p)) :
    ∀ᶠ k in atTop, WindRows A x y E l k := by
  obtain ⟨d₀,_⟩ := (A.betaDR p).exists_adapted
  obtain ⟨d,hd⟩ := rescale_basis l d₀
  let v (n : ℕ) m := (p ^ n : ℕ) • d m
  have hx : ∀ᶠ n in atTop, ∀ m, ∃ u, x.Col A (v n m) (Brume.ofMist p ∘ u) :=
    eventually_all.mpr (fun _ => Vapor.eventually_repCol ..)
  have hy : ∀ᶠ n in atTop, ∀ m, ∃ u, y.Col A (v n m) (Brume.ofMist p ∘ u) :=
    eventually_all.mpr (fun _ => Vapor.eventually_repCol ..)
  have hpick : ∀ᶠ n : ℕ in atTop, ∀ m, ∃ u,
      y.Row A ((p ^ n : ℕ) • d.coord m) (Brume.ofMist p ∘ u) :=
    eventually_all.mpr (fun _ => Vapor.eventually_repRow ..)
  obtain ⟨n,hx,hy,hp⟩ := (hx.and (hy.and hpick)).exists
  choose cx hcx using hx
  choose cy hcy using hy
  choose py hpy using hp
  obtain ⟨k,hk⟩ := (eventually_all.mpr
    (fun m => h _ _ _ (hcx m) (hcy m))).exists
  suffices hw : WindRows A x y E l (n+n+k) from
    (eventually_ge_atTop _).mono (fun _ => hw.mono)
  intro R _ I _ _ S i j P ps w a b ha hb bg
  unfold Wind.RowEq
  rw [pow_add, pow_add]
  refine traverse _ _ _ _
    (fun m => S.puff _ bg (x.unary A i) w.first.moored_leg (Brume.ofMist p ∘ cx m)) _ _ _ _
    (Sense.sum_waft_puff_rep w.second bg d _ hcy hpy y.bc) ?_
    (fun m => hk m w bg)
  intro m
  obtain ⟨s, hs⟩ := hd m
  have hl : l (v n m) = ((p ^ n * s : ℕ) : ℚ_[p]) := by
    unfold v
    rw [map_nsmul, hs, nsmul_eq_mul, Nat.cast_mul]
  exact (Sense.puff_waft_rep w.first bg (hcx m) ha x.bc hl).trans
    (Sense.puff_waft_rep w.second bg (hcy m) hb y.bc hl).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gale
