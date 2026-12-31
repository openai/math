module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Ledger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Thin
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Grid generation and homogeneity via high-site experiments

Assume families of high sites, a limiting ledger, and two
elementary payment properties for high stamps.

Force small rank gap by comparing the payment at all grid stations
to the ledger's relative cost bound. Transfer back to a fixed site.
This proves generation by any sufficiently large grid.

Conversely, applying grid generation to the high stations themselves
gives an approximation to the diagonal with no net limiting fee.
Hence the diagonal has maximal pressure on the weights: it is homogeneous.
-/


@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}
variable {σ : Type*} {b : BaseGeo X}

namespace Reel
variable (r : Reel b σ)

/-- All stamps below threshold at one site. -/
def Covered (P : σ) (e) (U : Sb X) :=
  ∀ u y z, 0 ≤ u → u + (b.L * y + z) < e → r.rect u ⟨P,y,z⟩ ≤ U

private lemma mesh1 (x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ s : Finset ℝ, ∀ y, 0 ≤ y → y ≤ x → ∃ z ∈ s, y ≤ z ∧ z ≤ y+d := by
  refine ⟨(Finset.range (⌈x/d⌉₊+1)).image (fun i : ℕ => (i:ℝ)*d),fun y y0 yx => ?_⟩
  let i := ⌈y/d⌉₊
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr <| Nat.lt_succ_of_le
    (show i ≤ _ from Nat.ceil_mono (div_le_div_of_nonneg_right yx hd.le))),
    (div_le_iff₀ hd).mp (Nat.le_ceil _),?_⟩
  have h : (i:ℝ) - 1 < y/d := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
  linarith only [(lt_div_iff₀ hd).mp h]


variable {ι : Type*} [Fintype ι]

/-- Use finitely many stamps for coverage of a finite grid with slack.
Predicate is on a family to allow varying sites; mesh uniform. -/
lemma mesh {J : Type*} (T : ι → J → σ) {e e'} (h : e < e')
    (W : (J → Sb X) → Prop) (bot : W ⊥) (sup : ∀ a, W a → ∀ b, W b → W (a ⊔ b))
    (stamp : ∀ i u y z, 0 ≤ u → u + (b.L*y+z) < e' →
      W (fun j => r.rect u ⟨T i j,y,z⟩)) :
    ∃ V, W V ∧ ∀ i j, r.Covered (T i j) e (V j) := by
  classical
  have L := b.pos
  let d := (e'-e) / (b.L+2)
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨s,k⟩ := mesh1 (max e (e/b.L)) hd
  let m := (Finset.univ (α:=ι) ×ˢ (s ×ˢ (s ×ˢ s))).filter fun (_,u,y,z) =>
    0 ≤ u ∧ u + (b.L*y + z) < e'
  let V : ι × ℝ × ℝ × ℝ → J → Sb X := fun (i,u,y,z) j => r.rect u ⟨T i j,y,z⟩
  refine ⟨m.sup V,Finset.sup_induction bot sup ?_,?_⟩
  · rintro ⟨i,u,y,z⟩ ht
    exact stamp i u y z (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2

  · intro i j u y z hu hx
    by_cases ne : r.rect u ⟨T i j,y,z⟩ = ⊥
    · rw [ne]
      exact bot_le
    obtain ⟨hy,hz⟩ : 0 < y ∧ 0 < z := r.rect_pos ne
    have a : u < e := by linarith only [hx,mul_pos L hy,hz]
    have w : y < e / b.L := (lt_div_iff₀ L).mpr (by linarith only [hx,hz,hu])
    have v : z < e := by linarith only [hx,mul_pos L hy,hu]
    obtain ⟨p,mp,p1,p2⟩ := k u hu (le_max_of_le_left a.le)
    obtain ⟨q,mq,q1,q2⟩ := k y hy.le (le_max_of_le_right w.le)
    obtain ⟨o,mo,o1,o2⟩ := k z hz.le (le_max_of_le_left v.le)
    have mm : (i,p,q,o) ∈ m := by
      refine Finset.mem_filter.mpr ⟨by simp [mp,mq,mo],hu.trans p1,?_⟩
      have : d*(b.L+2) = e'-e := div_mul_cancel₀ _ (by positivity)
      linarith only [p2,o2,this,mul_le_mul_of_nonneg_left q2 L.le,hx]
    exact (r.rect_mono p1 q1 o1).trans (Finset.le_sup (f:=V) mm j)


variable [Measured C] [LengthComplete C]

structure Experiment (P : σ) (T : ι → σ) where
  book : Ledger r P
  Q : ℕ → ℕ → σ
  inj (n) : Function.Injective (fun j => Q j n)

  grid (j u y z) : 0 ≤ u → book.Fin (steady (r.rect u ⟨T j,y,z⟩))
  burns (j) {u} : 0 ≤ u → ∀ i, i ≤ b.freq → book.Burns (Q j) u i

  /-- Coverage by V at grid stations means a high stamp R pays for
  its gap to V at every station, by the cost margin. -/
  bill {V u y z i e s} :
    book.Fin (steady V) → 0 ≤ u → i ≤ b.freq → 0 < s →
    u + (b.L*y + z) + s < e → (∀ j, r.Covered (T j) e V) →
    let R := r.patch (Q 0) u i y z
    (Fintype.card ι * s / b.L * i.lo) * (bulk R - bulk (R ⊓ steady V))
      ≤ book.fee R - book.fee (R ⊓ steady V)
  /-- If that gap is small, return to the fixed site. -/
  relay {V u y' y z' z i} :
    book.Fin (steady V) → 0 ≤ u → i ≤ b.freq → y' < y → z' < z →
    let R := r.patch (Q 0) u i y z
    bulk R ≤ bulk (R ⊓ steady V) →
    (b.band.bin i).lit ⊓ r.rect u ⟨P,y',z'⟩ ≤ V



omit [Measured C] [LengthComplete C] in
private lemma clip (s : Spool b σ) (p x) :
    s.pkt p (min (max 0 x) s.span.hi) = s.pkt p x := by
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,s.pkt_bot p h,s.pkt_bot p (min_le_left ..)]
  rw [max_eq_right h]
  rcases le_total x s.span.hi with k|k
  · rw [min_eq_left k]
  rw [min_eq_right k,s.pkt_top p k,s.pkt_top p le_rfl]

omit [Measured C] [LengthComplete C] in
private lemma clipped (s : Spool b σ) (x) :
    ∃ y ∈ Set.Icc 0 s.span.hi, (∀ p, s.pkt p y = s.pkt p x) ∧ min x s.span.hi ≤ y :=
  ⟨_, ⟨le_min (le_max_left ..) (s.lo.ge.trans s.span.ok),min_le_right ..⟩,
    fun _ => clip .., min_le_min_right _ (le_max_right ..)⟩

lemma Ledger.patch_free' {r : Reel b σ} {P : σ} (l : Ledger r P)
    {Q u} (h : ∀ i, i ≤ b.freq → l.Burns Q u i)
    {i} (hi : i ≤ b.freq) (y z) :
    l.Free (r.patch Q u i y z) := by
  obtain ⟨Y,a,b,-⟩ := clipped r.v y
  obtain ⟨Z,c,d,-⟩ := clipped r.h z
  have eq : r.patch Q u i Y Z = r.patch Q u i y z :=
    funext fun _ => by simp only [patch,rect_eq,b,d]
  exact eq ▸ l.patch_free h a c hi

def budget := b.L * (r.v.span.hi + r.h.span.hi / b.freq.lo)

/-- Margin: billing permits strict gain over the derivative bound for
extending above m. Uses x, the number of stations times ticket size. -/
def Margin (m x : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ t, b.freq.lo ≤ t → t ≤ b.L →
    c + (t*r.v.span.hi + r.h.span.hi - 2*m) ≤ x/b.L*t

omit [Measured C] [LengthComplete C] in
lemma margin_zero {x} (hx : r.budget < x) : r.Margin 0 x := by
  let t := x / b.L - r.v.span.hi
  have h : r.h.span.hi / b.freq.lo < t := by
    rw [show t = _ from rfl,lt_sub_iff_add_lt',lt_div_iff₀ b.pos,mul_comm]
    exact hx
  have ht := lt_of_le_of_lt (div_nonneg (r.h.lo.ge.trans r.h.span.ok) b.positive.le) h
  rw [div_lt_iff₀ b.positive] at h
  refine ⟨_, sub_pos.mpr h, fun _ k _ => ?_⟩
  have a := mul_le_mul_of_nonneg_left k ht.le
  unfold t at *
  linarith only [a]

namespace Experiment
variable {r} {P : σ} {T : ι → σ} (E : r.Experiment P T)

private lemma paid {V u y z e s m}
    (fin : E.book.Fin (steady V)) (h0 : 0 ≤ u) (cov : ∀ j, r.Covered (T j) e V)
    (hs : 0 < s) (low : u + (b.L*y + z) + s < e)
    (hm : m ∈ r.hdom) (mz : m ≤ z)
    (margin : r.Margin m (Fintype.card ι * s))
    (paid : ∀ n, r.rect u ⟨E.Q 0 n,y,m⟩ ≤ V) :
    let R := r.patch (E.Q 0) u b.freq y z
    bulk R ≤ bulk (R ⊓ steady V) := by
  obtain ⟨Y,dy,ey,-⟩ := clipped r.v y
  obtain ⟨Z,dz,ez,hz⟩ := clipped r.h z
  let R i := r.patch (E.Q 0) u i Y Z
  have eq i : R i = r.patch (E.Q 0) u i y z :=
    funext fun _ => by simp only [R,patch,rect_eq,ey,ez]
  obtain ⟨c,hc,k⟩ := margin
  let g U := c * (bulk U - bulk (U ⊓ steady V))
  rw [←eq]
  refine sub_nonpos.mp (nonpos_of_mul_nonpos_right (?_ : g (R _) ≤ 0) hc)
  refine E.book.no_escape g (E.burns 0 h0) dy dz ?_ ?_ le_rfl
  · intro i hi
    let U := R i ⊓ steady V
    have bU : U ≤ R i := inf_le_left
    have zsmall := (le_min mz hm.2).trans hz
    have lo : r.patch (E.Q 0) u i Y m ≤ U := by
      refine le_inf (fun _ => inf_le_inf le_rfl (r.rect_mono le_rfl le_rfl zsmall))
        (fun n => inf_le_right.trans ?_)
      rw [rect_eq,ey]
      exact paid n
    have h := E.burns 0 h0 i hi
    have bound := E.book.burn_bound hi h dy dz ⟨hm.1,zsmall⟩ lo bU
    have n : 0 ≤ E.book.net U := E.book.net_nonneg (E.book.inf (h.fin dy dz) fin)
    unfold Ledger.net at n
    have charge := E.bill fin h0 hi hs low cov
    rw [←eq] at charge
    dsimp only [g]
    linarith only [bound,n,charge,
      mul_le_mul_of_nonneg_right (k i.lo hi.1 (i.ok.trans hi.2))
        (sub_nonneg.mpr (bulk_mono bU))]
  · intro x _ y _ _
    unfold g
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ hc.le
    have l := bulk_split (x ⊓ steady V) (y ⊓ steady V)
    rw [inf_inf_inf_comm] at l
    have l1 := bulk_mono (show (x ⊓ y) ⊓ (steady V ⊓ steady V) ≤ x ⊓ y from inf_le_left)
    have l2 : (x ⊓ steady V) ⊔ (y ⊓ steady V) ≤ (x ⊔ y) ⊓ steady V :=
      sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
    linarith only [bulk_split x y,l,l1,bulk_mono l2]

include E

/-- Target stamps through vertical depth below d at age u. Charging at
the derivative rate for m if we can separately cover stamps shorter
horizontally, through depth m (and vertical depth d).

This separate coverage should work without the ticket: we get to take
a finite mesh for the main coverage argument and charge the full ticket
in the experiment, using slack in the target's own cost.
-/
lemma force {s m} (hs : 0 < s) (hm : m ∈ r.hdom)
    (margin : r.Margin m (Fintype.card ι * s)) {e U}
    (hu : ∀ j, r.Covered (T j) (e+s) U)
    {u y' z' d} (h0 : 0 ≤ u) (h : u + (b.L*y' + z') < e) (yd : y' < d)
    (short : ∀ V, (∀ j, r.Covered (T j) e V) → ∀ p, r.rect u ⟨p,d,m⟩ ≤ V) :
    r.rect u ⟨P,y',z'⟩ ≤ U := by
  obtain ⟨g,⟨ge,hg⟩,gs⟩ : ∃ g, (e < g ∧ u+(b.L*y'+z')+s < g) ∧ g < e+s := by
    obtain ⟨g,l,r⟩ := exists_between (max_lt (lt_add_of_pos_right e hs) (add_lt_add_left h s))
    exact ⟨_,max_lt_iff.mp l,r⟩

  obtain ⟨V,fin,vu,cov⟩ : ∃ V, E.book.Fin (steady V) ∧ V ≤ U ∧ ∀ j, r.Covered (T j) g V := by
    obtain ⟨W,⟨a,b'⟩,c⟩ := r.mesh (fun j (_ : Unit) => T j) gs
      (fun W => E.book.Fin (steady (W ())) ∧ W () ≤ U) ⟨E.book.bot_free.1,bot_le⟩
      (fun _ a _ b => ⟨E.book.sup a.1 b.1,sup_le a.2 b.2⟩)
      (fun j _ _ _ t p => ⟨E.grid _ _ _ _ t,hu j _ _ _ t p⟩)
    exact ⟨_,a,b',fun j => c j ()⟩
  apply le_trans _ vu
  obtain ⟨y,z,hy,hz,low⟩ : ∃ y z, y' < y ∧ z' < z ∧ u+(b.L*y + z)+s < g := by
    obtain ⟨x,hx,k⟩ := exists_between hg
    obtain ⟨w,hw,l⟩ := exists_between k
    refine ⟨(x-s-u-z') / b.L,z'+(w-x),(lt_div_iff₀ b.pos).mpr (by linarith only [hx]),
      lt_add_of_pos_right _ (sub_pos.mpr hw),?_⟩
    rw [mul_div_cancel₀ _ b.pos.ne']
    linarith only [l]
  have pre := short V (fun j u y z l k => cov j _ _ _ l (k.trans ge))
  rcases le_total z' m with k|k
  · exact (r.rect_mono le_rfl yd.le k).trans (pre P)
  have low' : u + (b.L*min y d + z) + s < g := by
    linarith only [low,mul_le_mul_of_nonneg_left (min_le_left y d) b.pos.le]
  have paid := E.paid fin h0 cov hs low' hm (k.trans hz.le) margin
    (fun _ => (r.rect_mono le_rfl (min_le_right ..) le_rfl).trans (pre _))
  simpa using E.relay fin h0 le_rfl (lt_min hy yd) hz paid

end Experiment

lemma crude {T : ι → σ} (test : ∀ P, Nonempty (r.Experiment P T))
    {s} (hs : 0 < s) (k : r.budget < Fintype.card ι * s) :
    r.Grid (Set.range T) s := by
  intro e U hu
  refine r.diag_le ?_
  rintro u h0 ⟨P,y',z'⟩ h
  change u + (b.L*y' + z') < e at h
  obtain ⟨E⟩ := test P
  obtain ⟨d,yd⟩ := exists_gt y'
  refine E.force hs ⟨le_rfl, r.h.lo.ge.trans r.h.span.ok⟩ (r.margin_zero k)
    (fun j u y z l k => hu u l _ ⟨j,rfl⟩ k) h0 h yd ?_
  intro V _ p
  simp [rect_eq, r.h.pkt_bot p le_rfl]

def Thorough :=
  ∀ {n} (T : Fin n → σ), Function.Injective T → ∀ P, Nonempty (r.Experiment P T)

lemma Thorough.grid (t : r.Thorough) {n} {T : Fin n → σ} (inj : Function.Injective T)
    {s} (hs : 0 < s) (k : r.budget < n * s) :
    r.Grid (Set.range T) s :=
  r.crude (t T inj) hs (by simpa using k)

open Filter _root_.Topology
open scoped RankMetric

lemma Thorough.homogeneous (test : r.Thorough) : r.Homogeneous := by
  intro P t e
  obtain ⟨E⟩ := test (Fin.elim0) (fun {i} => i.elim0) P
  refine E.book.keeps_of_gain ?_ _
  have bound (x : ℝ) (hx : x < e) :
      r.range * (rk (r.diag x) - rk (r.diag e)) ≤ E.book.gain (steady (r.diag e)) := by
    obtain ⟨y,xy,ye⟩ := exists_between hx
    obtain ⟨n,k⟩ := exists_nat_gt (r.budget/(y-x))
    rw [div_lt_iff₀ (sub_pos.mpr xy)] at k
    let T (j : Fin n) := E.Q j
    obtain ⟨V,⟨f,h⟩,cov⟩ := r.mesh T ye
      (fun V => E.book.Free V ∧ V ≤ steady (r.diag e))
      ⟨E.book.bot_free,bot_le⟩
      (fun _ a _ b => ⟨E.book.free_sup a.1 b.1,sup_le a.2 b.2⟩)
      (by
        intro j u v z h0 low
        refine ⟨?_,fun _ => r.rect_diag h0 low⟩
        have eq : r.patch (T j) u b.freq v z = fun m => r.rect u ⟨T j m,v,z⟩ :=
          funext fun _ => by simp [patch]
        rw [← eq]
        exact E.book.patch_free' (E.burns j h0) le_rfl v z)
    have l : steady (r.diag x) ≤ V := by
      intro m
      have inj : Function.Injective (fun j => T j m) := (E.inj m).comp Fin.val_injective
      apply test.grid r inj (sub_pos.mpr xy) k
      rintro u h0 ⟨p,a,b⟩ ⟨j,rfl⟩ hs
      exact cov j m u _ _ h0 (by rwa [add_sub_cancel] at hs)
    have d := E.book.diff_lower h
    have w := bulk_mono l
    have s := f.2
    unfold Ledger.net at s
    rw [bulk_steady] at d w
    linarith only [d,s,E.book.fee_nn f.1,mul_le_mul_of_nonneg_left w r.range_nn]
  let A := {x // x < e}
  let : Nonempty A := (exists_lt e).elim fun z h => ⟨⟨z,h⟩⟩
  have lim : Tendsto (fun x : A => rk (r.diag x)) atTop (𝓝 (rk (r.diag e))) := by
    rw [r.diag_left e]
    exact (continuous_rk.tendsto _).comp (tendsto_atTop_iSup
      (fun _ _ h => r.diag_le (fun _ hu _ g => r.rect_diag hu (g.trans_le h))))
  simpa using le_of_tendsto' ((lim.sub_const _).const_mul _) (fun x => bound x x.2)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel
