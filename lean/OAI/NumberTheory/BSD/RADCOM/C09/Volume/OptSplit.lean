module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Iris

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Weaver Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical Profile

variable {W : Coh}

section
variable [W.Metric] {A : W.C.Ob} (b : W.Bundle A)
include b

/-- Two lower domains X,Y of Z. Their capacity gains on [s,t] add to
at most that for Z plus a charge for the overlap. We sort the optimizing
cuts themselves, avoiding integration: the three sort into a cut of X,
one of Y, and the union in Z, with union rank at least sum of the two
t-side ranks minus overlap. -/
lemma split_capacity {X Y Z : W.G.Cut} (hx : X ≤ Z) (hy : Y ≤ Z)
    {s t : ℝ} (h : s ≤ t) :
    (W.cap A X t - W.cap A X s) + (W.cap A Y t - W.cap A Y s) ≤
      W.cap A Z t - W.cap A Z s + (t-s) * len (X ⊓ Y) := by
  obtain ⟨x,p,hx',ex⟩ := b.exists_cap X t
  obtain ⟨y,q,hy',ey⟩ := b.exists_cap Y t
  obtain ⟨z,r,hz,ez⟩ := b.exists_cap Z s
  have rank : len x + len y ≤ len ((z ⊔ x) ⊔ y) + len (X ⊓ Y) := by
    rw [← len_val x y, add_comm]
    exact add_le_add (len_mono (sup_le_sup le_sup_right le_rfl))
      (len_mono (inf_le_inf hx' hy'))
  have e := b.le_cap (r.inf p) (inf_le_right.trans hx') s
  have f := b.le_cap ((r.sup p).inf q) (inf_le_right.trans hy') s
  have g := b.le_cap ((r.sup p).sup q) (sup_le (sup_le hz (hx'.trans hx)) (hy'.trans hy)) t
  have m := W.supermod r p
  have n := W.supermod (r.sup p) q
  have k := mul_le_mul_of_nonneg_left rank (sub_nonneg.mpr h)
  linear_combination e + f + g - ex - ey - ez + m + n + k
    - s * len_val z x - s * len_val (z ⊔ x) y

/-- A cut carrying full capacity remains so on smaller domains. -/
lemma cap_on_opt {M N X : W.G.Cut} {t : ℝ} (hN : N ≤ M)
    (e : W.cap A M t ≤ W.cap A N t) (hX : X ≤ M) :
    W.cap A X t ≤ W.cap A (X ⊓ N) t := by
  linarith [b.cap_sort X N (le_refl t), b.cap_mono (sup_le hX hN) t]

end

namespace Weaver.Link
variable [C08.StarTheory.{0}] [W.Core] [W.Scaled] {G : QGroup} {a : ℕ}
  {L : Weaver W G} {R : Rotor W G} [R.Law] [R.HasTapes]
  {S : Sky G a} (h : L.Link R S) {ι : Type} [Finite ι]
include h

theorem splitRaw [S.Basic] : S.SplitRaw := by
  intro ι _ E hE w s t hs p q r hp hq hr hpq hpr
  have := h.ready
  let c : L.Cloth ι := ⟨palette ι, w⟩
  have k (p) (hp : ∀ i, S.regular (p i)) :
      S.irisInc E w s t p =
        W.cap c.obj (c.fieldCut E p) t - W.cap c.obj (c.fieldCut E p) s := by
    have e := c.cap_field h hE (fun i => Sky.Basic.regular_lsc (hp i))
    rw [e,e]
    rfl
  have e : S.irisLen E (q ⊔ r) w = len (c.fieldCut E q ⊓ c.fieldCut E r) := by
    rw [← c.field_sup]
    exact (c.len_field h hE _).symm
  rw [k _ hp, k _ hq, k _ hr, e]
  exact split_capacity c.bundle (c.field_anti E hpq) (c.field_anti E hpr) hs

private theorem iris_zip (p r : ι → Profile G)
    (hp : ∀ i, (p i).Lsc) (hr : ∀ i, (r i).Lsc) (hs : ∀ i, r i ≪ₚ p i)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E D : Edges ι (Profile G)} (_ : E.Lsc) (_ : D.Lsc)
      (_ : ∀ i j, D i j ≤ E i j) (w) {q : ι → Profile G} (_ : ∀ i, (q i).Lsc),
      S.iris E (p+q) w t ≤ S.iris D r (fun i => w i - (q i).mass) t +
        ε * S.irisLen E q w + C * (t * S.irisLen E q w - S.iris E q w t) := by
  have := h.ready
  obtain ⟨z,hz⟩ := (Set.finite_range (palette ι)).exists_notMem
  let T := L.tape z t
  have width : T.width = t := max_eq_left ht.le
  obtain ⟨C,hC,unif⟩ := (h.normal z t).star_spec.uniform hp hr hs hε
  refine ⟨C,hC,?_⟩
  intro E D hE hD hle w q hq
  let c : L.Cloth ι := ⟨palette ι,w⟩
  let A := c.obj
  let M := c.fieldCut E q
  let X := c.fieldCut E (p+q)
  let Y := c.fieldCut D q
  obtain ⟨N,rN,hN,opt⟩ := c.bundle.exists_cap M t
  have fullcap : W.cap A M t ≤ W.cap A N t :=
    opt ▸ c.bundle.le_cap rN le_rfl t
  have hX : X ≤ M := c.field_anti E (fun i => le_add_of_nonneg_left zero_le)
  have sub : X ⊓ N ≤ (c.net N).kernel p 1 := by
    rw [c.net_kernel rN.le]
    simp_rw [Profile.rt_one]
    exact le_inf inf_le_right
      (inf_le_left.trans ((c.field_le_kernels ..).trans
        (c.kernels_anti (fun i => le_add_of_nonneg_right zero_le))))
  let Dg (N) := (c.net N).diag T (W.η.ob T.obj).full r
  have dg : Dg N ≤ Dg Y := by
    unfold Dg
    rw [c.net_diag le_rfl rN.le, c.net_diag le_rfl (c.field_le ..)]
    exact inf_le_inf le_rfl (mul_le_mul' le_rfl (hN.trans (inf_le_inf (c.sec_anti hle) le_rfl)))
  have bound := (unif (c.input_net h.toNormal rN) c.neutral (c.neutral_net_side N) 1).1
  rw [Z.R_one, Coh.capAt_one, width, div_one] at bound
  have eM : W.cap A M t = S.iris E q w t := c.cap_field h hE hq t
  have lM : len M = S.irisLen E q w := c.len_field h hE q
  have eY : len (Dg Y) = S.iris D r (fun i => w i - (q i).mass) t :=
    c.len_probe_field h hD hr hz t q
  rw [← eY, ← lM, ← eM]
  calc
    _ = W.cap A X t := (c.cap_field h hE (fun i => (hp i).add (hq i)) t).symm
    _ ≤ W.cap A (X ⊓ N) t := cap_on_opt c.bundle hN fullcap hX
    _ ≤ len (Dg N) + (ε * len N - C * W.deg A N) :=
      (c.bundle.cap_mono sub t).trans bound
    _ = len (Dg N) + ε * len N + C * (t * len N - W.cap A M t) := by
      rw [← opt]
      dsimp [A]
      ring
    _ ≤ _ := by
      have ld := len_mono dg
      have ln := len_mono hN
      gcongr

theorem zip [S.Basic] : S.Zip := by
  constructor
  intro ι _ B x n u ε hu hε
  let p := (B.profile G).out x
  let D := B.shrink n
  let r := (D.profile G).out x
  obtain ⟨C,hC,hzip⟩ := h.iris_zip p r
    (fun _ => Packet.lsc_profile G _) (fun _ => Packet.lsc_profile G _)
    (fun j => (B x j).shrink_compactlyBelow G n) hu hε
  refine ⟨C,hC,?_⟩
  intro A w hw w' m
  let q := (A.profile G).out x
  have row : ((B+A).profile G).out x = p + q :=
    funext fun j => Packet.profile_add G (B x j) (A x j)
  have row' : ((D+A.away x).profile G).out x = r := by
    funext j; simp [r, Edges.out]
  have row'' : ((B.away x + A).profile G).out x = q := by
    funext j; simp [q, Edges.out]
  have sx : w' x = u := by simp [w',Edges.diag,hw]
  have widths : verase w' x = fun j => verase w x j - (q j).mass := by
    funext j
    change w j - (A x j).mass = w j - ((A x j).profile G).mass
    rw [Packet.mass_profile _ S.full]
  rw [S.raw_as_iris ((B+A).profile_lsc G) w x, row,
    S.raw_as_iris ((B.shrink n+A.away x).profile_lsc G) w' x, row',
    S.raw_as_iris ((B.away x + A).profile_lsc G) w x, row'', hw, sx]
  unfold m
  simp only [widths, ← Edges.profile_erase, Edges.erase_add, Edges.erase_away]
  refine hzip (Edges.profile_lsc _ G) (Edges.profile_lsc _ G) ?_ _ (fun i => (A x i).lsc_profile _)
  intro i j
  simp only [Edges.profile_add, Edges.add_apply]
  exact add_le_add_left ((B i j).profile_shrink_le G n) _

end Weaver.Link
end OAI.NumberTheory.BSD.RADCOM.C09
