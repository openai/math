module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Orb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Shade

/-!
# Harbor: deck centering at multi-prime tiles

Norm-compatibility of theta and `Orb` imply centering:
the product over the deck group at multi-prime level
of such a unit is exactly one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove
open CategoryTheory Common Plate Esis Spray Garden Polar
open Esis.Edge
open scoped Analytic
open Comb (G)

variable {D : ℕ} [Tall D]

private abbrev fiber (M : Label D) (R : Tile D) (p : ℕ) :=
  {y : Tor // p • y = spot M R}

private def idx (p : ℕ) (R : Tile D) : Finset (Tile D) :=
  {S | p • S = R}

private lemma hit (p : ℕ) (dp : p ∣ D) (M : Label D) (R Q : Tile D) (e : p • Q = R)
    (y : Tor) (ey : p • y = spot M R) :
    ∃ S ∈ idx p R, spot M S = y := by
  have dm : D • y = 0 := by
    obtain ⟨x,f⟩ := dvd_iff_exists_eq_mul_left.mp dp
    rw [f,mul_smul,ey,← e,map_nsmul,← mul_smul,← f]
    exact (exists_spot M _).mp ⟨_,rfl⟩
  obtain ⟨S,rfl⟩ := (exists_spot M y).mpr dm
  exact ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,spot_injective M ((map_nsmul ..).trans ey)⟩,rfl⟩


private lemma roll (p : ℕ) (dp : p ∣ D) (M : Label D) (R Q : Tile D) (e : p • Q = R)
    [Finite (fiber M R p)] (T : Tor → ℂ) :
    ∏ S ∈ idx p R, T (spot M S) = ∏ᶠ y : fiber M R p, T y := by
  let := Fintype.ofFinite (fiber M R p)
  rw [finprod_eq_prod_of_fintype]
  refine Finset.prod_bij (fun S s => ⟨spot M S, ?_⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ eq => spot_injective M (congrArg Subtype.val eq)) ?_ (fun _ _ => rfl)
  · rw [← map_nsmul,(Finset.mem_filter.mp s).2]
  · intro y _
    obtain ⟨S,s,h⟩ := hit p dp M R Q e _ y.prop
    exact ⟨S,s,Subtype.ext h⟩

private def dollar (M : Label D) (w : Plane 0) (a : vine D 0 ⟶ G) : ℂˣ :=
  ((a.hom.app here ((book D 0 here).ch M w)) : ℂˣ)

variable {c : ℕ}


omit [Tall D] in
lemma bright_tile (h : c.Coprime D) {P : Tile D} (hP : P ≠ 0) :
    c • P ≠ 0 :=
  fun z => hP (two_scalars h z (tile_order P))

lemma bright (h : c.Coprime D) {P : Tile D} (hP : P ≠ 0) (M : Label D) :
    c • spot M P ≠ 0 :=
  nsmul_spot_ne (bright_tile h hP) M

theorem center_unit {d : Book.Deck (vine D 0) (book D 0 here)}
    {P : Tile D} (hc : c.Coprime 6) (h : c.Coprime D) (hP : Color P) :
    Center d (Garden.unit c P) := by
  intro x
  obtain ⟨M,w,hw,rfl⟩ := (book _ _ here).onto x
  have read (Q : Tile D) (hQ : Q ≠ 0) (N : Label D) :
      (dollar N w (Garden.unit c Q) : ℂ) = thetaAt c w.1 (spot N Q) := by
    rw [dollar,book_root]
    exact unit_rootPt hc (bright_tile h hQ) here N hw
  let f Q := Additive.ofMul (dollar M w (Garden.unit c Q))
  have hf (p : ℕ) (hp : p.Prime) (dp : p ∣ D)
      (R Q : Tile D) (nz : R ≠ 0) (e : p • Q = R) :
      ∑ S ∈ idx p R, f S = f R := by
    apply Additive.toMul.injective
    apply Units.ext
    simp [f]
    have : NeZero p := ⟨hp.ne_zero⟩
    have r := thetaAt_div hc hw p (h.of_dvd_right dp) (bright h nz M)
    rw [read R nz M,← r,← roll p dp M R Q e]
    refine Finset.prod_congr rfl fun S s => read _ ?_ M
    rintro rfl
    exact nz ((Finset.mem_filter.mp s).2.symm.trans (smul_zero _))
  have k := congrArg (fun x => x.toMul.val) (hP.sum_zero f hf)
  simp [f] at k
  refine (Finset.prod_congr rfl ?_).trans k

  intro g _
  rw [d.deck_ch g M hw]
  refine (read P hP.ne_zero _).trans ?_
  rw [read _ (by simpa using hP.ne_zero) M]
  change thetaAt c _ (Edge.mark D (display _ P)) = _
  rw [display_mul]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove
