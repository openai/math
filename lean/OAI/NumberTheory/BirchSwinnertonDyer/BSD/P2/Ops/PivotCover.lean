module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Board.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Targets
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Independent prescriptions

After pivot selection: trimming, tiled-cokernel argument, prescription lemma.
-/

@[expose] public noncomputable section

/-!
## Geometry of the targets

Discard outer layer of groups, trim remaining groups.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Ops

open Filter Topology Classical
namespace Board

/-- Scales: parent h, group v, child δ, input s=v−δ. -/
structure Scale (m : ℕ) (h : ℝ) where
  v : ℝ
  δ : ℝ
  s : ℝ
  large : 2 < (m:ℝ)
  δpos : 0 < δ
  mδ : m*δ = v
  mv : m*v = h
  add : s+δ = v

namespace Scale

variable {m : ℕ} {h : ℝ} (a : Scale m h)

lemma exists_of (hm : 2 < (m:ℝ)) (hh : 0 < h) : Nonempty (Scale m h) := by
  have hm' : 0 < (m:ℝ) := by linarith
  exact ⟨h/m,h/m/m,h/m-h/m/m,hm,by positivity,mul_div_cancel₀ _ hm'.ne',
    mul_div_cancel₀ _ hm'.ne',sub_add_cancel ..⟩

section
include a

lemma mpos : 0 < (m:ℝ) := by linarith only [a.large]

lemma mpos' : 0 < m := Nat.cast_pos.mp a.mpos

lemma room : 0 < a.v - 2*a.δ :=
  sub_pos.mpr ((mul_lt_mul_of_pos_right a.large a.δpos).trans_eq a.mδ)

lemma vpos : 0 < a.v := by linarith only [a.room,a.δpos]
lemma spos : 0 < a.s := by linarith only [a.room,a.δpos,a.add]
lemma sv : a.s < a.v := by linarith only [a.δpos,a.add]

lemma sh : a.s < h := a.sv.trans
  ((lt_mul_of_one_lt_left a.vpos (by linarith only [a.large] : 1 < (m:ℝ))).trans_eq a.mv)

lemma hpos : 0 < h := a.spos.trans a.sh

lemma mm : (↑(m*m):ℝ)*a.δ = h := by rw [Nat.cast_mul,mul_assoc,a.mδ,a.mv]

end

variable {d : Type} {D : Finset d}

abbrev Key (D : Finset d) (m : ℕ) := (d → ℝ) × (D → Fin (m-2))

def groupIndex (w : Key D m) (i : D) : Fin m :=
  ⟨(w.2 i).val + 1, by have := (w.2 i).isLt; omega⟩

variable {w w' : Key D m}

def cornerPt (w : Key D m) : d → ℝ := corner a.v (groupIndex w) + w.1

def group (w : Key D m) := cell D a.v (a.cornerPt w)

def target (w : Key D m) := trimBox D a.δ (a.group w)

lemma group_sub : a.group w ≤ cell D h w.1 :=
  (step_le a.vpos.le _).trans_eq (congrArg (fun z => cell D z w.1) a.mv)

lemma corner_mem : a.cornerPt w ∈ children D (m*m) a.δ w.1 := by
  simpa [cornerPt,a.mδ] using group_mem (t:=a.δ) (x:=w.1) a.mpos' (groupIndex w)

lemma corner_add : patch D a.s + cell D a.δ (a.cornerPt w) = a.group w := by
  rw [← cell_zero (s:=a.s),cell_add a.spos.le a.δpos.le,a.add,zero_add]; rfl

lemma outer : Inside D a.s (a.group w) (cell D h w.1) := by
  refine ⟨a.group_sub, fun i hi => ?_⟩
  have wl := (w.2 ⟨i,hi⟩).isLt
  have wu : ((w.2 ⟨i,hi⟩).val:ℝ)+3 ≤ m := by exact_mod_cast (by omega : (w.2 _).val+3 ≤ m)
  simp [group,cell,cornerPt,corner,groupIndex,hi,a.vpos.le,a.hpos.le]
  constructor
  · linarith only [mul_nonneg (Nat.cast_nonneg (w.2 ⟨i,hi⟩).val) a.vpos.le, a.sv]
  · linarith only [mul_le_mul_of_nonneg_right wu a.vpos.le, a.sv, a.mv]

lemma ends {i} (hi : i ∈ D) :
    (a.target w i).fst = (a.group w i).fst + a.δ ∧
    (a.target w i).snd = (a.group w i).snd - a.δ := by
  simp [target,trimBox,hi,group,cell,a.vpos.le]
  linarith only [a.room]

lemma trim : Inside D a.δ (a.target w) (a.group w) := by
  refine ⟨fun i => ?_, fun _ hi => ⟨(a.ends hi).1.ge,(a.ends hi).2.le⟩⟩
  by_cases hi : i ∈ D
  · simp [NonemptyInterval.le_def,(a.ends hi).1,(a.ends hi).2,a.δpos.le]
  · simp [target,trimBox,hi]

lemma vol : (a.target w).volOn D = (a.v-2*a.δ)^D.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [NonemptyInterval.length,(a.ends hi).1,(a.ends hi).2]
  simp [group,cell,hi,a.vpos.le]; ring

lemma vol_pos : 0 < (a.target w).volOn D := by rw [a.vol]; exact pow_pos a.room _

variable {l : List (d → ℝ)}

lemma apart (hd : disjoint D h l) (hw : w.1 ∈ l) (hw' : w'.1 ∈ l)
    (hne : w ≠ w') : Apart D (a.group w) (a.group w') := by
  by_cases he : w.1 = w'.1
  · unfold group cornerPt
    rw [he]
    apply separated a.vpos.le
    exact fun he' => hne (Prod.ext he (funext fun i => Fin.ext (Nat.succ.inj
      (congrArg Fin.val (congrFun he' i)))))
  · exact (hd.apart hw hw' he).mono a.group_sub a.group_sub

def fraction (k m : ℕ) : ℝ := (1-2/m)^(2*k)

lemma fraction_nonneg (k m : ℕ) : 0 ≤ fraction k m := by
  unfold fraction
  rw [pow_mul]; positivity

lemma retained (k) :
    ((m-2 : ℕ):ℝ)^k * (a.v-2*a.δ)^k = fraction k m * h^k := by
  have hm : 2 ≤ m := by exact_mod_cast a.large.le
  have he : ((m:ℝ)-2) * (a.v-2*a.δ) = (1-2/m)^2*h := by
    calc
      _ = ((m:ℝ)-2) * (m*a.δ-2*a.δ) := by rw [a.mδ]
      _ = (1-2/m)^2 * (m*(m*a.δ)) := by
        have := a.mpos
        field_simp
      _ = _ := by rw [a.mδ,a.mv]
  rw [← mul_pow,Nat.cast_sub hm,Nat.cast_ofNat,he,mul_pow,fraction,pow_mul]

lemma large_gap (k : ℕ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 2 < (m:ℝ) ∧ r - ε ≤ fraction k m * (r - ε/2) := by
  have ht : Tendsto (fraction k) atTop (𝓝 1) := by
    unfold fraction
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop (2:ℝ)).const_sub
      1).pow (2*k)
  have ht' := (ht.mul_const (r-ε/2)).eventually_const_le
    (show r-ε < _ by linarith only [hε])
  exact ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2:ℝ))).and ht').exists

end Scale

end Board

end BSD.P2.Ops


namespace BSD.P2.Ops

open Filter Topology Classical

variable {d : Type} {D : Finset d}
variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

lemma Gauge.push_sup₀ (g : Gauge A L) {ι : Type*} (a) (u : Finset ι) (f) :
    g.push a (u.sup f) = u.sup (fun i => g.push a (f i)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [ih]

namespace Board

variable (b : Board D A L)

/-- Can tile by translations commuting with a; shift C; preserves lengths on boxes. -/
structure TileArrow (C : Box d) (a : A) : Prop where
  bounds : b.Bounds a C
  size (B) : b.size (b.push a (b.W B)) = b.size (b.W B)
  translates : ∀ z : d → ℝ, (∀ i ∉ D, z i = 0) →
    ∃ a' : A, IsUnit a' ∧ Commute a' a ∧
      (∀ C, b.push a' (b.W C) = b.W (C + pointBox z))

private lemma deficit_total {ι : Type} (O : ι → Box d) (M : ι → L)
    (hm : ∀ i, M i ≤ b.W (O i))
    (hp : ∀ i j, i ≠ j → b.W (O i) ⊓ b.W (O j) ≤ M i)
    (l : Finset ι) :
    ∑ i ∈ l, (b.size (b.W (O i)) - b.size (M i)) =
      b.size (l.sup fun i => b.W (O i)) - b.size (l.sup M) := by
  induction l using Finset.induction_on with
  | empty => simp
  | @insert i l hi ih =>
    have hle : l.sup M ≤ l.sup fun j => b.W (O j) := Finset.sup_mono_fun fun _ _ => hm _
    have overlap : M i ⊓ l.sup M = b.W (O i) ⊓ l.sup fun j => b.W (O j) := by
      refine le_antisymm (inf_le_inf (hm _) hle) ?_
      rw [b.W_inf_sup_distrib]
      refine Finset.sup_le fun j hj => ?_
      have hne := ne_of_mem_of_not_mem hj hi
      exact le_inf (hp _ _ hne.symm)
        ((inf_comm ..).trans_le ((hp _ _ hne).trans (Finset.le_sup hj)))
    rw [Finset.sum_insert hi, ih, Finset.sup_insert, Finset.sup_insert]
    have wf := b.fin_sup₀ (s:=l) (fun j _ => b.fin_W (O j))
    linarith only [b.valuation (b.fin_W (O i)) wf,
      b.valuation (b.fin_down (hm i) (b.fin_W _)) (b.fin_down hle wf),
      congrArg b.size overlap]

variable {s δ : ℝ} {x : d → ℝ} {T : Box d}

private lemma miss (hs : 0 ≤ s) (hd : 0 ≤ δ)
    (ht : Inside D δ T (patch D s + cell D δ x))
    {n} {v w : D → Fin n} (h : v ≠ w) :
    Apart D T ((patch D s + cell D δ x) + pointBox (corner s w - corner s v)) := by
  obtain ⟨i,hi,hsep⟩ := separated (x:=x) hs h
  obtain ⟨l,u⟩ := ht.ends i hi
  refine ⟨i,hi,?_⟩
  simp [cell,hi,hs,hd] at hsep l u ⊢
  exact hsep.imp (fun p => by linarith only [p,u]) (fun p => by linarith only [p,l])

variable {b} {a : A} (ha : b.TileArrow (cell D δ x) a)
include ha

private lemma tile_inequality (hs : 0 ≤ s) (hd : 0 ≤ δ)
    (ht : Inside D δ T (patch D s + cell D δ x))
    (M : L) (hm : M ≤ b.W (patch D s + cell D δ x)) (input : b.push a (b.W (patch D s)) ≤ M)
    (other : ∀ B, Apart D T B → b.W (patch D s + cell D δ x) ⊓ b.W B ≤ M)
    (n : ℕ) :
    n ^ D.card * (b.size (b.W (patch D s + cell D δ x)) - b.size M) ≤
      b.density * ((n*s+δ) ^ D.card - (n*s) ^ D.card) := by
  let C := cell D δ x
  let O := patch D s + C
  let f (v : D → Fin n) := O + pointBox (corner s v)
  choose u hu hc hw using fun v : D → Fin n => ha.translates (corner s v)
    (fun i h => _root_.dite_eq_right h)
  let g v := b.push (u v) M
  have gw v : g v ≤ b.W (f v) := (b.push_mono _ hm).trans_eq (hw _ _)
  have capture v w (hne : v ≠ w) : b.W (f v) ⊓ b.W (f w) ≤ g v := by
    have h := b.push_mono (u v) (other _ (miss hs hd ht hne))
    rw [b.push_inf (hu v),hw,hw] at h
    rwa [add_assoc _ (pointBox (_-_)), pointBox_add_pointBox, sub_add_cancel] at h
  let big := patch D (n*s)
  have cov : b.push a (b.W big) ≤ Finset.univ.sup g := by
    rw [b.W_tiled n hs,b.push_sup₀]
    refine Finset.sup_mono_fun fun v _ => ?_
    rw [← hw, ← b.push_mul, ← hc, b.push_mul]
    exact b.push_mono _ input
  have sub : (Finset.univ.sup fun v => b.W (f v)) ≤ b.W (big+C) :=
    Finset.sup_le fun v _ => b.W_mono
      ((add_right_comm ..).trans_le (add_le_add (tile_le hs v) le_rfl))

  have deficit v : b.size (b.W (f v)) - b.size (g v) = b.size (b.W O) - b.size M := by
    dsimp [f,g]
    rw [← hw,b.size_push (hu v) (b.fin_W _), b.size_push (hu v) (b.fin_down hm (b.fin_W _))]
  have sum := b.deficit_total f g gw capture Finset.univ
  simp [deficit] at sum
  rw [mul_sub]
  refine sum.trans_le ((sub_le_sub (b.size_mono sub (b.fin_W _)) (b.size_mono cov
    (b.fin_sup₀ fun v _ => b.fin_down (gw v) (b.fin_W _)))).trans ?_)
  have hbig : 0 ≤ n*s := mul_nonneg (Nat.cast_nonneg _) hs
  unfold big C
  rw [ha.size, b.size_W, b.size_W, patch_vol hbig, mul_sub,
    ← cell_zero (s:=n*s), cell_add hbig hd, cell_vol (add_nonneg hbig hd)]

/-- The target in the output is covered by Q as soon as Q covers the rest
(of the output) and receives a applied to the input. -/
theorem TileArrow.fill (hs : 0 ≤ s) (hd : 0 ≤ δ)
    (ht : Inside D δ T (patch D s + cell D δ x))
    {Q} (input : b.push a (b.W (patch D s)) ≤ Q)
    (other : ∀ B, Apart D T B → b.W (patch D s + cell D δ x) ⊓ b.W B ≤ Q) :
    b.W T ≤ Q := by
  refine (b.W_mono ht.sub).trans (inf_eq_left.mp
    (b.eq_of_size inf_le_left (b.fin_W _) (sub_nonpos.mp ?_)))
  have lim : Tendsto (fun n : ℕ => b.density * ((s+δ/n)^D.card - s^D.card)) atTop (𝓝 0) := by
    simpa using ((((tendsto_natCast_atTop_atTop.const_div_atTop δ).const_add s).pow
      D.card).sub_const (s^D.card)).const_mul b.density
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← mul_le_mul_iff_right₀ (pow_pos hpos D.card), mul_left_comm _ b.density,
    mul_sub _ (_ ^ _) (_ ^ _), ← mul_pow, ← mul_pow, mul_add, mul_div_cancel₀ _ hpos.ne']
  exact tile_inequality ha hs hd ht _ inf_le_left (le_inf (ha.bounds _) input)
    (fun _ h => le_inf inf_le_left (other _ h)) n

end Board

end BSD.P2.Ops


namespace BSD.P2.Ops
namespace Board
open Classical

variable {d : Type} {D : Finset d}
variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (b : Board D A L)

/-- Density-one board and shift hypothesis. For cells C (or any subboxes of
the top cube) with nonzero pivot relative to X and a tail list/set, can find
a tileable shift operator for C, sending a narrow initial cube into Y plus
the correspondingly expanded tail. -/
structure Tickets (r e : ℝ) (X Y : L) : Prop where
  dense : b.density = 1
  pos : 0 < r
  bound : X ≤ b.W (patch D r)
  room : 0 < e
  arrow : ∀ (E : Finset (Box d)), (∀ C ∈ E, C ≤ patch D r) →
      ∀ C ≤ patch D r, b.W C ⊓ (X ⊔ E.sup b.W) ≠ ⊥ →
      ∃ a, b.TileArrow C a ∧ ∀ t, 0 < t → t ≤ e →
        b.push a (b.W (patch D t)) ≤ Y ⊔ E.sup (fun C => b.W (C + patch D t))

namespace Tickets
variable {b} {X Y : L} {r e g : ℝ} {l : List (d → ℝ)} {x : d → ℝ}
variable (h : b.Tickets r e X Y)
include h

private lemma top : patch D r ≤ patch D (r+e) :=
  patch_mono (le_add_of_nonneg_right h.room.le)

open Scale

private lemma on_grid {m : ℕ} (a : Scale m g) (he : g ≤ e)
    (grid : b.Subdivides (patch D r) g l) :
    ∃ p : Targets D (patch D (r+e)), (∀ B ∈ p.get, B ≤ patch D r) ∧
      p.gross = fraction D.card m * ((b.good (m*m) a.δ g X l).card * g^D.card) ∧
      b.W (patch D (r+e)) ≤ Y ⊔ p.error.sup b.W := by
  let F := b.good (m*m) a.δ g X l
  let K : Finset (Key D m) := F ×ˢ Finset.univ
  have mem (w) (hw : w ∈ K) := b.good_sub (Finset.mem_product.mp hw).1
  have under (w) (hw : w ∈ K) : a.group w ≤ patch D r :=
    a.group_sub.trans (grid.slots _ (mem w hw))
  have apart {w w'} (hw : w ∈ K) (hw' : w' ∈ K) (hne : w ≠ w') :
      Apart D (a.target w) (a.target w') :=
    (a.apart grid.disjoint (mem w hw) (mem w' hw') hne).mono a.trim.sub a.trim.sub

  let T := K.image a.target
  have small : ∀ B ∈ T, B ≤ patch D r := by
    intro B h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    exact a.trim.sub.trans (under w hw)
  obtain ⟨p,get⟩ := b.complete_targets h.dense T
    (fun B hb => (small B hb).trans h.top)
    (by
      intro B hb
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hb
      exact a.vol_pos)
    (by
      intro B hb C hc hne
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp hc
      exact apart hw hw' (mt (congrArg _) hne))
  refine ⟨p,by rwa [get],?_,?_⟩
  · have inj : Set.InjOn a.target K := fun w hw w' hw' he =>
      of_not_not fun hn => (apart hw hw' hn).ne a.vol_pos he
    rw [Targets.gross,get,Finset.sum_image inj]
    simp [vol,K,F,mul_assoc,a.retained]
    ring

  let Q := Y ⊔ p.error.sup b.W

  -- Inductively cover expanded parents, starting at the end.
  have exp (l') (hs : l' <:+ l) :
      ∀ x ∈ l', b.W (cell D g x + patch D a.s) ≤ Q := by
    induction l' with
    | nil => simp
    | cons x l' ih =>
      have hs' := (List.suffix_cons _ _).trans hs
      specialize ih hs'
      intro z hz
      rcases List.mem_cons.mp hz with hzx|hz'
      swap
      · exact ih z hz'
      subst z
      have hx : x ∈ l := hs.subset List.mem_cons_self
      have hc : cell D g x + patch D a.s ≤ patch D (r+e) := by
        rw [← patch_add_patch h.pos.le h.room.le]
        exact add_le_add (grid.slots x hx) (patch_mono (a.sh.le.trans he))
      apply b.target_cut_le p hc
      intro B hb
      by_cases hg : B ∈ p.get
      swap
      · exact Or.inr (le_sup_of_le_right (Finset.le_sup (Finset.mem_sdiff.mpr ⟨hb,hg⟩)))
      rw [get] at hg
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
      by_cases heq : w.1 = x
      swap
      · exact Or.inl ((a.outer.apart a.spos.le
          (grid.disjoint.apart (mem w hw) hx heq)).mono a.trim.sub le_rfl)
      right
      have test := b.at_good (grid.disjoint.nodup a.hpos) (Finset.mem_product.mp hw).1
        (heq.symm ▸ hs)
      let C := cell D a.δ (a.cornerPt w)
      let E := l'.toFinset.image (cell D g)
      obtain ⟨u,tile,send⟩ := h.arrow E
        (by simpa [E] using fun y hy => grid.slots y (hs'.subset hy))
        C (LE.le.trans (le_add_of_nonneg_left patch_nonneg)
            (a.corner_add.trans_le (under w hw)))
        (by simpa [E,C,stack,Function.comp_def] using test _ a.corner_mem)

      refine tile.fill a.spos.le a.δpos.le (by rw [a.corner_add]; exact a.trim) ?_ ?_
      · refine (send _ a.spos (a.sh.le.trans he)).trans
          (sup_le le_sup_left (Finset.sup_le fun C hc => ?_))
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
        exact ih y (List.mem_toFinset.mp hy)
      · rw [a.corner_add]
        intro C hC
        refine le_sup_of_le_right (b.miss_get p ((under w hw).trans h.top) ?_)
        intro B hb
        rw [get] at hb
        obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp hb
        by_cases hww : w' = w
        · exact Or.inr (hww ▸ hC)
        · exact Or.inl ((a.apart grid.disjoint (mem w' hw') (mem w hw) hww).mono
            a.trim.sub le_rfl)

  have inner : b.W (patch D r) ≤ Q := by
    rw [← grid.stack, b.stack_le]
    exact fun x hx => (b.W_mono (le_add_of_nonneg_right patch_nonneg)).trans (exp l ⟨[],rfl⟩ x hx)
  rw [b.split_target p]
  refine Finset.sup_le fun B hb => ?_
  by_cases hg : B ∈ p.get
  · exact (b.W_mono (small B (get ▸ hg))).trans inner
  · exact le_sup_of_le_right (Finset.le_sup (Finset.mem_sdiff.mpr ⟨hb,hg⟩))

/-- Spike prescription: independent control on targets in the original cube,
after padding. The final coverage modulo complementary cells says exactly
that Y projects onto the sum of target objects (when Y is under the enlarged top). -/
theorem prescribe {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Targets D (patch D (r+e)), (∀ B ∈ p.get, B ≤ patch D r) ∧
      b.size X - ε ≤ p.gross ∧
      b.W (patch D (r+e)) ≤ Y ⊔ p.error.sup b.W := by
  obtain ⟨m,hm,hgap⟩ := large_gap D.card (b.size X) hε
  have hm' : 0 < m := Nat.cast_pos.mp (lt_trans (by norm_num) hm)
  obtain ⟨g,l,hg,he,grid,hgood⟩ := b.many_good h.dense h.bound h.pos h.room
    (Nat.mul_pos hm' hm') (half_pos hε)
  obtain ⟨a⟩ := Scale.exists_of hm hg
  obtain ⟨p,small,mass,cover⟩ := h.on_grid a he grid
  refine ⟨p,small,?_,cover⟩
  rw [mass]
  exact hgap.trans (mul_le_mul_of_nonneg_left (hgood _ a.δpos a.mm) (fraction_nonneg ..))

end Tickets

end Board

end BSD.P2.Ops

end OAI.NumberTheory.BirchSwinnertonDyer
