module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SampleLocation

/-!
# The second scale

To find one exact low locus containing a set, it's enough to
know how to stay put when moored at a larger scale.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Set

abbrev Region [M : World] (i : Ix) := ★(Set (i.α → ℂ))

section
variable [M : World] [Arith M]
variable {i : Ix}

structure Moored (u : ★ ℝ) (S : Region i) (x : Space i) (r : Chart i) : Prop where
  mem : ☆(x ∈ S)
  pay : Pays (.poly u) x
  cap : Captures (.low u) r x
  stays : ∃ D : ★ ℝ, Poly u D ∧ 0 ≤ D ∧
    ∀ y : Space i, ☆(y ∈ S) → Pays (.poly u) y →
      ☆(dist y x) ≤ sExp (-D) → ☆(y ∈ r.zeros)

/-- SecondScale condition: whenever moored, in fact the whole region
is in the low locus. -/
def SecondScale (u : ★ ℝ) (S : Region i) : Prop :=
  ∀ x r, Moored u S x r → ☆(S ⊆ r.hull x)

end

/-- Enlarging scale while keeping all poly points in S. -/
theorem rescale :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ S : Region i, (∀ x : Space i, Pays (.poly u) x → ☆(x ∈ S)) →
        ∃ v, Huge v ∧ Subpower v u ∧ ∀ x : Space i, Pays (.poly v) x → ☆(x ∈ S) := by
  eventually M =>
  have := ‡book
  intro i hi u hu S cover
  obtain ⟨v,h⟩ :
      ∃ v : ★ ℝ, ∀ n : ℕ, u^n ≤ v ∧
        ∀ x : Space i, (∀ j, FitsCost (v^n) (v^n) (atIdx x j)) → ☆(x ∈ S) := by
    saturate
    intro s
    refine ⟨u ^ s.sup id, fun n hn => ⟨pow_le_pow_right₀ hu.one_le
      (Finset.le_sup (f := id) hn),fun x hx => ?_⟩⟩
    have p := (Poly.self.pow hu.nonneg (s.sup id) hu).pow
      (pow_nonneg hu.nonneg _) n hu
    exact cover x (fun j => Paid.of_fits (hx j) p p (soundPoly hu))
  have hv := hu.of_le (by simpa using (h 1).1 : u ≤ v)
  refine ⟨v,hv,(subpower_iff_pow hv hu.nonneg).mpr (fun n => (h n).1),fun x hx => ?_⟩
  have g := soundPoly hv
  obtain ⟨d,hd,hx'⟩ := (‡Pays.request g hi hx).uniform g.wide
  obtain ⟨n,le⟩ := hd
  refine (h n).2 x (fun j => fits_mono ?_ le le)
  transfer [hx']; exact hx' j

private theorem moor_inside :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {D}, Poly u D → ∀ {S : Region i} {x : Space i},
        ☆(x ∈ S) → Pays (.poly u) x →
          ∃ y r, Moored u S y r ∧ ☆(dist y x) ≤ sExp (-D) := by
  eventually M =>
  intro i hi u hu D hD S x hx px
  let T : Set (Space i) := {y | ☆(y ∈ S) ∧ Pays (.poly u) y ∧
    ∃ d, Poly u d ∧ ☆(dist y x) + sExp (-d) ≤ sExp (-D)}
  have xT : x ∈ T := ⟨hx,px,D,hD,by transfer; simp⟩
  obtain ⟨y,⟨hy,py,d,hd,dy⟩,r,e,cap,he,he0,h⟩ :=
    ‡moor hi hu T ⟨x,xT⟩ (fun _ hy => hy.2.1)
  refine ⟨y,r,⟨hy,py,cap,?_⟩,le_trans (le_add_of_nonneg_right
    (RealAPI.exp_pos _).le) dy⟩
  have p := he.max (hd.add (Poly.one hu) hu)
  refine ⟨_,p,he0.trans (le_max_left ..),fun z hz pz near =>
    h z ⟨hz,pz,_,p,?_⟩ (near.trans (RealAPI.exp_le_exp.mpr
      (neg_le_neg (le_max_left ..))))⟩
  transfer [near,dy]
  have two : 2 * Real.exp (-(max e (d+1))) ≤ Real.exp (-d) := by
    refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [le_max_right e (d+1)]
  linarith only [two,near,dy,dist_triangle z y x]

open AG in
lemma Root.absorb {ι : Type} [Fintype ι] (r : Root ι) {x : ι → ℂ} (hx : x ∈ r.base)
    {s} (hs : ZC s) (hi : ZI s) (hxs : x ∈ s) (h : s ⊆ r.zeros) :
    s ⊆ r.hull x := by
  have nx : x ∈ s ∩ r.principal := ⟨hxs,r.base_principal hx⟩
  have c := (hi.inter r.zo_principal ⟨_,nx⟩).connected_of_zlc
    (hs.zlc.inter r.zo_principal.zlc)
  rw [← hs.zcl_eq,← hi.zcl_inter r.zo_principal ⟨_,nx⟩]
  exact zcl_minimal ((c.isPreconnected.subset_connectedComponentIn nx
    (by rw [r.base_eq]; exact inter_subset_inter_left _ h)).trans subset_closure)
    (r.zc_hull hx)

theorem sample_of_holding :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ S : Region i, (∃ x : Space i, ☆(x ∈ S) ∧ Pays (.poly u) x) →
        (∀ v, Huge v → Subpower v u → SecondScale v S) →
          ∃ x : Space i, ☆(x ∈ S) ∧ Pays (.poly u) x ∧
            ∀ r, Captures (.low u) r x → ☆(S ⊆ r.hull x) := by
  eventually M =>
  have := ‡book
  intro i hi u hu S some hold
  obtain ⟨x,⟨hx,px⟩,r,D,cap,hD,-,disk⟩ := ‡moor hi hu
    {x : Space i | ☆(x ∈ S) ∧ Pays (.poly u) x} some (fun _ h => h.2)
  obtain ⟨T,e⟩ : ∃ T : Region i, ∀ y : Space i,
      ☆(y ∈ T) ↔ (☆(y ∈ S) → ☆(dist y x) ≤ sExp (-D) → ☆(y ∈ r.zeros)) := by
    transfer; exact ⟨{y | _},fun _ => Iff.rfl⟩
  obtain ⟨v,hv,uv,hT⟩ := ‡rescale hi hu T
    (fun y py => (e y).mpr (fun hy => disk y ⟨hy,py⟩))
  obtain ⟨y,p,my,near⟩ := ‡moor_inside hi hv (hD.trans uv.poly hu.nonneg hv)
    hx (fun j => (px j).step (poly_poly hv uv.poly hu.nonneg))
  have cover := hold v hv uv _ _ my
  have sub := ‡Captures.zeros hi (strongLow hv) my.cap
    (‡RootPay.step (soundLow hu) (low_low hv uv.poly hu.nonneg) cap.pay)
    ((e y).mp (hT y my.pay) my.mem near)
  refine ⟨x,hx,px,fun r' cap' => ?_⟩
  have eq := ‡Captures.equal hi (strongLow hu) cap' cap
  have mx := cap.mem
  have my' := my.cap.mem
  transfer [cover,hx,sub,eq,mx,my']
  rw [eq]
  exact cover.trans (r.absorb mx (p.zc_hull my') (p.zi_hull my') (cover hx) sub)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
