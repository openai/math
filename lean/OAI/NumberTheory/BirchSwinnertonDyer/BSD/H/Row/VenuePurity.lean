module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Venue.VenueRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.Cross

/-!
# Purity in venue geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open H2

section
variable {G : Rig} {S : Raw G} [S.Geo] {A B : G}

theorem cross_le_gap (x : S.pt A) {a b : S.pt B} {t}
    (h : a ≤ b) (k : b ≤ shift t a) :
    cross 0 x a b ≤ t * gap x 0 :=
  calc
    _ ≤ cross 0 (x ⊔ 0) a b := by
      rw [← add_cross_left 0 x (x ⊔ 0)]
      exact le_add_of_nonneg_right (cross_nonneg le_sup_left h)
    _ ≤ cross 0 (x ⊔ 0) a (shift t a) := by
      rw [← add_cross_right _ _ a b (shift t a)]
      exact le_add_of_nonneg_right (cross_nonneg le_sup_right k)
    _ = _ := by rw [cross_comm,cross_shift,cross_self_left,zero_add];rfl

theorem pure_of_upper [S.AllTight] (x : S.pt A)
    (h : ∀ {B : G} {a b : S.pt B} {t : ℝ}, 0 ≤ t → a ≤ b → b ≤ shift t a →
      cross 0 x a b ≤ vol x * (vol b - vol a)) : PureMean x := by
  have eq {B : G} {a b : S.pt B} {t : ℝ} (ht : 0 ≤ t) (hab : a ≤ b) (k : b ≤ shift t a) :
      cross 0 x a b = vol x * (vol b - vol a) := by
    refine (h ht hab k).antisymm ?_
    have hc := h ht k (shift_mono le_rfl hab)
    rw [vol_shift,Raw.mass_eq] at hc
    have r := add_cross_right 0 x a b (shift t a)
    rw [cross_comm _ _ a (shift t a),cross_shift,cross_self_left,vol_zero] at r
    linarith

  rw [pureMean_iff]
  intro B a b
  refine (isClosed_eq (f := cross 0 x a) (g := fun w => vol x * (vol w - vol a))
    (by fun_prop) (by fun_prop)).closure_subset_iff.mpr ?_ (near a b)
  intro w hw
  change cross 0 x a w = _
  obtain ⟨r,hr,hl,hu⟩ := hw
  have hs : a ≤ shift r a := by simpa using shift_mono hr (le_refl a)
  have hw' : shift r a ≤ shift (2*r) w := by
    have hh := shift_mono (le_refl (2*r)) hl
    rwa [shift_shift,show 2*r + -r = r by ring] at hh
  have k := add_cross_right 0 x a w (shift r a)
  rw [eq hr hs le_rfl,eq (by positivity) hu hw'] at k
  linarith


theorem pure_restr {C : G} (s : SumFrame A B C) {z : S.pt C}
    (h : PureMean z) (k : PureMean (prj s z)) : PureMean (rst s z) := by
  rw [pureMean_iff]
  intro V a b
  have t := cross_grade s z a b
  rw [k.eq,h.eq,← Raw.vol_grade s z] at t
  apply mul_left_cancel₀ (share_pos B A).ne'
  linarith

end


open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical

variable {I J K R : Type} [Nonempty I] [Field K] {M : Menu I} [CommRing R] [CharZero R]
  {X Y Z W X' Y' Z' : M.rig R}

namespace Venue

variable (v : Venue J K M R)


instance : v.raw.AllTight := ⟨fun _ => inferInstance⟩

open Plane hiding shift
open _root_.Filter Filter Topology
variable {v} {p : Plane v.hub (v.shape X)} {s : v.raw.pt X}
  {a b : v.raw.completion.pt Y} {t : ℝ}

private theorem gap_origin {d} (hd : 0 < d) (hp : Frayed v.axis (v.lot X) p)
    (hq : Q v.axis (v.lot X) d p (base _ _) ≤ wt X)
    (hs : Holds s (sheet p)) : gap (v.raw.cmp s) 0 ≤ d := by
  have k := curve.sharp hp (Opp.origin (v.fits X)) (v.hub.limited_one _) hd 0
  rw [zero_div,Real.exp_zero,mul_one,Plane.act_one,curve,hp.ready.raise_zero] at k
  rw [gap,← v.raw.cmp_zero X,← v.raw.cmp_sup,Raw.vol_cmp,Raw.vol_cmp,← gap,
    hs.gap (v.holds_zero _),div_le_iff₀ (wt_pos X)]
  exact k.trans (mul_le_mul_of_nonneg_left hq hd.le)


private theorem nonpos {d} (hd : 0 < d) (hp : Frayed v.axis (v.lot X) p)
    (hq : Q v.axis (v.lot X) d p (base _ _) ≤ wt X)
    (hs : Holds s (sheet p)) (ht : 0 ≤ t) (h : a ≤ b) (k : b ≤ shift t a) :
    cross 0 (v.raw.cmp s) a b ≤ 0 := by
  have bound (n : ℕ) : 2 ^ n * cross 0 (v.raw.cmp s) a b ≤ t*d := by
    induction n generalizing X with
    | zero =>
      rw [pow_zero,one_mul]
      exact (cross_le_gap _ h k).trans (mul_le_mul_of_nonneg_left (gap_origin hd hp hq hs) ht)
    | succ n ih =>
      have ss : Holds (s ⊗ₛ s) (sheet (p.ten p)) := by
        rw [← bind_sheet]
        exact hs.ten hs
      have q : Q v.axis (v.lot X * v.lot X) d (p.ten p) (base v.hub (v.shape X * v.shape X)) ≤
          wt (X ⊗ X) := by
        rw [← ten_base,wt_tensor,Q_ten hd hp.full.good (.origin (v.fits X))
          hp.full.good (.origin (v.fits X))]
        exact mul_le_mul hq hq Q_nonneg (wt_pos _).le
      have r := ih (X:=X ⊗ X) (hp.ten hp) q ss
      rw [Raw.cmp_ten,← v.raw.completion.ten_zero_zero X X,cross_ten_left,← two_mul] at r
      rwa [pow_succ,mul_assoc]
  by_contra! hg
  obtain ⟨n,r⟩ := pow_unbounded_of_one_lt
    (t*d / cross 0 (v.raw.cmp s) a b) (show (1 : ℝ) < 2 by norm_num)
  exact ((div_lt_iff₀ hg).mp r).not_ge (bound n)

theorem pure_frayed (hp : Frayed v.axis (v.lot X) p) (hs : Holds s (sheet p)) :
    PureMean (v.raw.cmp s) := by
  apply pure_of_upper
  intro Y a b t ht h k
  rw [Raw.vol_cmp]
  apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi (vol s)) tendsto_id).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hv : V v.axis (v.lot X) p + -r * (v.lot X).size v.hub (v.shape X) < 0 := by
    change vol s < r at hr
    rw [hs.vol,total,hp.value,div_lt_iff₀ (wt_pos _)] at hr
    rw [v.size_wt]
    linarith
  obtain ⟨d,hd,hd'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hp.full.origin_limit.shift (-r)).slope_lim.eventually (gt_mem_nhds hv))).exists
  have q : Q v.axis (v.lot X) d (Plane.shift (-r) p) (base _ _) ≤ wt X := by
    unfold slope at hd'
    rw [v.size_wt] at hd'
    exact (sub_neg.mp (neg_of_mul_neg_right hd' hd.le)).le
  have hh := hs.shift (-r)
  rw [raise_sheet] at hh
  have g := nonpos hd (hp.shift _) q hh ht h k
  rw [Raw.cmp_shift,cross_shift] at g
  rw [id_eq]
  linarith only [g]


/-- Produce a register in the grade realizing given positive integral lot count. -/
theorem find_reg {A : Shape J} (ha : (v.lot X).Whole A) :
    ∃ Y, Gd X Y ∧ Nonempty (Reindex A (v.shape Y)) := by
  obtain ⟨_, h, ha⟩ := ha
  obtain ⟨Y,g,e⟩ := gd_count X _ h
  exact ⟨Y,g,Reindex.of_card_eq fun j => by rw [v.card,ha,e,← v.lot_eq g]⟩

/-- Pad each presentation so its auxiliary summand occurs in the menu. -/
theorem witness {x : v.Bands X} (h : v.Valid X x) :
    ∃ Y, Gd X Y ∧ ∃ p : Plane v.hub (v.shape X + v.shape Y),
      Frayed v.axis (v.lot X) p ∧ pull (inl _ _ K) (sheet p) = x := by
  obtain ⟨C,p,hp,rfl⟩ := h.out
  obtain ⟨D,hd⟩ := hp.fits.right.pad
  obtain ⟨Y,g,⟨e⟩⟩ := find_reg hd
  have hp' := hp.sum (Aligned.origin hd.fits.right).frayed
  have r := ((v.hub.parts_left (v.shape X) C).incl
    (v.hub.parts_left _ D)).frame.symm.basis
  have b := ((v.hub.frame_one (v.shape X)).bidi (v.hub.frame_mat e)).basis
  refine ⟨Y,g,_,(hp'.basis r).basis b,?_⟩
  rw [b.sheet_pull,pull_pull,bidi_inl,mm_one,r.sheet_pull,pull_pull,cols_inl,
      ← pull_pull,sheet_sum,inl_blockSum]


theorem pure_seat (s : v.raw.pt X) : PureMean (v.raw.cmp s) := by
  obtain ⟨x,hx⟩ := Seat.exists_rep s
  obtain ⟨Y,g,p,hp,rfl⟩ := witness hx.ok
  let Z := Menu.sum X Y g
  let r : SumFrame Y X Z := (Menu.frame g).swap
  let u : v.raw.pt Z := v.usher Z hp.ready
  have hu : Holds u (sheet p) := v.holds_usher Z _
  have hr : rst r u = s := (hu.restr r).eq hx (by
    change pull (v.mat (Menu.frame g).inl) _ = _
    rw [v.mat_inl])
  rw [← hr,Raw.cmp_restr]
  refine pure_restr r (pure_frayed hp hu) ?_
  rw [← Raw.cmp_proj]
  have ht := hu.proj r
  have parts := (v.parts r).swap
  rw [parts.split.pushes] at ht
  apply pure_frayed _ ht
  exact Frayed.proj (by rw [← v.lot_eq g]; exact hp) parts.split

instance : v.raw.Factor := by
  constructor
  intro X Y x x' y y'
  have h := (pure_seat x).between (pure_seat x') (v.raw.cmp y) (v.raw.cmp y')
  simpa [cross,← Raw.cmp_ten] using h

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
