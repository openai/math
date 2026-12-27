module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Setup.Tickets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Good

/-!
# Basis tables and opposition for tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
open Flat Filter Topology Mat Plane
open scoped Classical ENNReal

variable {I R J K : Type} [CommRing R] [NormedField K] {A B C D : Shape I}

namespace SiteMap

variable (s : SiteMap I R J K)

@[instance_reducible] def view : s.Sample → I := s.σ ∘ s.first
@[instance_reducible] def shape (A : Shape I) := A.pull s.view

def mapped (a : Mat A B R) : Mat (s.shape A) (s.shape B) K :=
  (s.map a).pull s.first

theorem mapped_one : s.mapped (1 : Mat A A R) = 1 := by
  rw [mapped,s.map_one]; rfl

theorem mapped_mm (a : Mat A B R) (b : Mat B C R) :
    s.mapped (a ◆ b) = s.mapped a ◆ s.mapped b := by
  rw [mapped,s.map_mm]; rfl

theorem mapped_tr (a : Mat A B R) :
    s.mapped a.tr = (s.mapped a).tr := rfl

theorem mapped_bidi (a : Mat A B R) (b : Mat C D R) :
    s.mapped (bidi a b) = bidi (s.mapped a) (s.mapped b) :=
  Mat.map_bidi s.ϕ (a.pull s.view) (b.pull s.view)

theorem good (j : s.Sample) (r : R) : (s.hub.p j).logVal (s.ϕ r) ≤ 0 :=
  ((s.temp_base _).nonpos_iff (s.temp_pos _)).mpr (s.integral _)

theorem ok (a : Mat A B R) : s.hub.OK (s.mapped a) :=
  Hub.ok_of_ev (.of_forall fun _ _ _ => s.good ..)


theorem frame (e : Coords A B R) :
    s.hub.Frame (s.mapped e.mat) (s.mapped e.inv) :=
  ⟨⟨by rw [← s.mapped_mm,e.mat_inv,s.mapped_one],
    by rw [← s.mapped_mm,e.inv_mat,s.mapped_one]⟩,s.ok _,s.ok _⟩

def token (c : ℝ) : s.Sample → K :=
  if 0 < c then s.hub.cash c
  else if c < 0 then (s.hub.cash (-c))⁻¹ else 1

@[simp] theorem token_zero : s.token 0 = 1 := by simp [token]

theorem token_neg (c) : s.token (-c) = (s.token c)⁻¹ := by
  rcases lt_trichotomy 0 c with h|h|h
  · simp [token,h,h.not_gt]
  · subst c; simp
  · simp [token,h,h.not_gt]

theorem pays_token (c) : s.hub.Pays (s.token c) (fun _ => c) := by
  unfold token
  split
  · exact s.hub.pays_cash _
  split
  · have h := (s.hub.pays_cash (-c)).inv
    change s.hub.Pays _ (fun _ => - -c) at h
    simpa using h
  · have : c = 0 := by linarith
    subst c
    exact s.hub.pays_one

theorem log_token (c j) : (s.hub.p j).logVal (s.token c j) = ↑c :=
  s.pays_token c j

def dial (f : Score A) : Mat (s.shape A) (s.shape A) K :=
  fun j => Matrix.diagonal (fun a => s.token (f (s.view j) a) j)

@[simp] theorem tr_dial (f : Score A) : (s.dial f).tr = s.dial f := by
  funext j
  exact Matrix.diagonal_transpose _


theorem mul_dial (f : Score A) {B} (m : Mat B (s.shape A) K) (j b a) :
    (m ◆ s.dial f) j b a = m j b a * s.token (f (s.view j) a) j :=
  Matrix.mul_diagonal _ _ _ _

theorem dial_mul (f : Score A) {B} (m : Mat (s.shape A) B K) (j a b) :
    (s.dial f ◆ m) j a b = s.token (f (s.view j) a) j * m j a b :=
  Matrix.diagonal_mul _ _ _ _

@[simp] theorem dial_zero : s.dial (0 : Score A) = 1 := by
  ext; simp [dial,Matrix.diagonal_apply,Matrix.one_apply]

theorem dial_concat (f : Score A) (g : Score B) :
    s.dial (f.concat g) = bidi (s.dial f) (s.dial g) := by
  ext j x y
  cases x <;> cases y <;> simp [dial,Matrix.diagonal_apply]
  · rename_i x y
    change _ = s.dial f j x y
    rw [dial, Matrix.diagonal_apply]
    exact if_congr Sum.inl.inj_iff rfl rfl
  · rfl
  · rfl
  · rename_i x y
    change _ = s.dial g j x y
    rw [dial, Matrix.diagonal_apply]
    exact if_congr Sum.inr.inj_iff rfl rfl

theorem dial_cancel (f : Score A) : s.dial f ◆ s.dial (-f) = 1 := by
  ext j a b
  rw [mul_dial, Score.neg_apply, token_neg]
  simp only [dial,Matrix.diagonal_apply,Pi.inv_apply,one_apply,Matrix.one_apply]
  split
  · subst b; exact mul_inv_cancel₀ ((s.pays_token _).ne_zero j)
  · simp


theorem limited_dial (f : Score A) : s.hub.Limited (s.dial f) := by
  obtain ⟨c,h⟩ := f.bound
  refine ⟨c,(Hub.bound_iff _).mpr (Hub.ok_of_ev (.of_forall fun j x y => ?_))⟩
  change (s.hub.p j).logVal (s.hub.cash (-c) j * s.dial f j x y) ≤ 0
  rw [dial,Matrix.diagonal_apply]
  split
  · rw [LogVal.map_mul,s.log_token, show (s.hub.p j).logVal (s.hub.cash (-c) j) = ↑(-c) from
      s.hub.pays_cash _ _,
      ← WithBot.coe_add,← WithBot.coe_zero,WithBot.coe_le_coe]
    linarith [(abs_le.mp (h (s.view j) x)).2]
  · simp

theorem basis_dial (f : Score A) : s.hub.Basis (s.dial f) (s.dial (-f)) :=
  ⟨⟨s.dial_cancel _,by simpa using s.dial_cancel (-f)⟩,s.limited_dial _,s.limited_dial _⟩

/-- Plane of a scored basis. -/
def chart (e : Coords A B R) (f : Score B) : Plane s.hub (s.shape A) :=
  act (s.mapped e.mat ◆ s.dial f) (base s.hub _)


theorem chart_zero (e : Coords A B R) : s.chart e 0 = base s.hub (s.shape A) := by
  rw [chart,dial_zero,mm_one,(s.frame e).act_base]

theorem chart_mul (d : Coords A C R) (e : Coords C B R) (f : Score B) :
    s.chart (d.mul e) f = act (s.mapped d.mat) (s.chart e f) := by
  rw [chart,chart,Coords.mat_mul,s.mapped_mm,act_act,mm_assoc]

theorem chart_bidi (d : Coords A B R) (e : Coords C D R) (f : Score B) (g : Score D) :
    s.chart (d.bidi e) (f.concat g) = (s.chart d f).sum (s.chart e g) := by
  rw [chart,chart,chart,Coords.mat_bidi,mapped_bidi,dial_concat,bidi_mm,← bidi_sum,
    sum_base]
  rfl

theorem chart_opp (e : Coords A B R) (f : Score B)
    {g} (hg : Lot.Fits g (s.shape A)) (a : Axis) :
    Opp a g (s.chart e f) (s.chart e.dual (-f)) := by
  have b := (s.frame e).basis.mm (s.basis_dial f)
  have h := (Opp.origin (e:=a) (b.symm.fits hg)).basis b
  rwa [tr_mm,tr_dial,← mapped_tr] at h


theorem chart_le {d : Coords A B R} {f : Score B} {e : Coords A C R} {g : Score C}
    (h : s.Carries d f e g) : s.chart d f ≤ s.chart e g := by
  have b := (s.frame e).basis.mm (s.basis_dial g)
  rw [chart,chart, ← b.symm.act_le,act_act,act_base_le,mm_assoc,
    ← mm_assoc (s.mapped e.inv),← s.mapped_mm]
  apply Hub.ok_of_ev
  filter_upwards [s.outer.eventually h] with i hi c a
  have hm : (s.hub.p i).logVal (s.mapped (e.inv ◆ d.mat) i c a) ≤
      ↑(g (s.view i) c - f (s.view i) a) := by
    refine ((s.temp_base i.1).le_iff (s.temp_pos i.1)).mpr ?_
    rw [mul_comm]
    exact hi c a
  rw [dial_mul,mul_dial, LogVal.map_mul,LogVal.map_mul,s.log_token,s.log_token,Score.neg_apply]
  refine (add_le_add le_rfl (add_le_add hm le_rfl)).trans ?_
  rw [← WithBot.coe_add (g (s.view i) c - _),sub_add_cancel,← WithBot.coe_add]
  simp


def Reads (x : Scroll (A.pull s.σ) K) (p : Plane s.hub (s.shape A)) : Prop :=
  ∃ X : s.Ticket (A.pull s.σ), X.Prints x ∧ X.plane = p

variable {s} {x y : Scroll (A.pull s.σ) K} {p q : Plane s.hub (s.shape A)}

theorem exists_reads (h : s.Near x) : ∃ p, s.Reads x p := by
  obtain ⟨_,e⟩ := Setup.Ticket.exists_prints h
  exact ⟨_,_,e,rfl⟩

theorem Reads.congr (h : s.Reads x p) (e : ∀ᶠ j in s.u, x j = y j) : s.Reads y p := by
  obtain ⟨_,hx,rfl⟩ := h
  refine ⟨_,?_,rfl⟩
  filter_upwards [hx,e] with _ a b using a.trans b

theorem Reads.quote (h : s.Reads x p) (k : s.Reads y q) {d} (hd : 0 < d) :
    s.quote y x d = (d:EReal) * ENNReal.log (rate (rev s.e) (s.shape A).card d p q) := by
  obtain ⟨_,hx,rfl⟩ := h
  obtain ⟨_,hy,rfl⟩ := k
  exact hx.quote hy hd

theorem Reads.act (h : s.Reads x p) (a : Mat B A R) :
    s.Reads (x.act (s.map a)) (act (s.mapped a) p) := by
  obtain ⟨X,hx,rfl⟩ := h
  exact ⟨_,hx.act _,X.plane_act _⟩

theorem Reads.shift (h : s.Reads x p) (c) :
    s.Reads (x.shift (fun j => s.L j * c)) (shift c p) := by
  obtain ⟨X,hx,rfl⟩ := h
  exact ⟨_,hx.shift _,X.plane_shift _⟩


theorem Reads.tensor (h : s.Reads x p) {z : Scroll (B.pull s.σ) K} {r}
    (k : s.Reads z r) : s.Reads (A:=A*B) (x.tensor z) (p.ten r) := by
  obtain ⟨X,hx,rfl⟩ := h
  obtain ⟨Y,hz,rfl⟩ := k
  exact ⟨_,hx.tensor hz,X.plane_tensor Y⟩

section
variable (s) (e : Coords A B R) (f : Score B) (hb : ∀ i, 0 < B.card i)

@[instance_reducible] private def tableLeaf (j) : Leaf Base K ((A.pull s.σ) j) where
  col := B (s.σ j)
  ne := Fintype.card_pos_iff.mp (hb _)
  L := Layout.leg 0 (f (s.σ j))
  a := s.map e.mat j

@[instance_reducible] private def tableTicket : s.Ticket (A.pull s.σ) where
  page := s.tableLeaf e f hb
  close _ he := .of_forall fun _ =>
    Format.leg_on (subset_tube _ he.le (Set.mem_singleton 0)) _
  cut i := s.tableLeaf e f hb i.1
  capture j := by
    have : Finite (s.tableLeaf e f hb j).col := inferInstanceAs (Finite (B (s.σ j)))
    exact .refl _
  ft := (s.shape B).finite
  payment i b := s.token (f (s.view i) b) i
  funded i := ⟨Format.Local.sep (p:=0) (by intro _ _ h; rw [h rfl]),fun _ => s.log_token ..⟩


include hb in
private theorem table_read : s.Reads (s.table e f) (s.chart e f) := by
  let X := s.tableTicket e f hb
  refine ⟨X,.of_forall (fun j => ?_),?_⟩
  · change Factor.map (s.place j)
      (Factor.of (.leg 0 (fun b => s.L j * f (s.σ j) b)) (s.map e.mat j)) = _
    rw [Factor.map_of,Layout.map_leg,s.place_zero]; rfl
  let F : Col s.hub (s.shape B) := X.col
  have em : X.mat = s.mapped e.mat ◆ s.dial f := by
    ext i a b; exact (s.mul_dial f (s.mapped e.mat) i a b).symm
  have u : F.Free (s.hub.here (s.shape B)) 1 := by
    rw [← Mat.graph_id]
    exact Col.of_inlay (s.hub.here_inlay (s.shape B))
  have v : (s.hub.here (s.shape B)).Free F 1 := by simpa using u.tr
  rw [Setup.Ticket.plane,em,chart,act_base]
  exact le_antisymm (span_le.mpr ⟨_,v,mm_one _⟩) (span_le.mpr ⟨_,u,mm_one _⟩)

theorem reads_table [CharZero R] (ha : ∀ i, 0 < A.card i) :
    s.Reads (s.table e f) (s.chart e f) :=
  table_read _ _ _ (fun i => e.card i ▸ ha i)

theorem reads_origin (ha : ∀ i, 0 < A.card i) :
    s.Reads (Scroll.origin (A.pull s.σ)) (base s.hub _) := by
  rw [← table_refl_zero,← s.chart_zero (.refl A R)]
  exact table_read _ _ _ ha

end


private theorem Reads.finite_iff (h : s.Reads x p) (k : s.Reads y q) {d} (hd : 0 < d) :
    s.quote y x d ≠ ⊤ ↔ rate (rev s.e) (s.shape A).card d p q ≠ ∞ := by
  rw [h.quote k hd,EReal.mul_ne_top]
  simp [hd.le,hd.not_ge]

private theorem Reads.zero_iff (h : s.Reads x p) (k : s.Reads y q) {d} (hd : 0 < d) :
    s.quote y x d = 0 ↔ rate (rev s.e) (s.shape A).card d p q = 1 := by
  rw [h.quote k hd,mul_eq_zero,or_iff_right (by simp [hd.ne']),← ENNReal.log_one]
  exact ENNReal.logHomeomorph.injective.eq_iff

variable (ha : ∀ i, 0 < A.card i) {g : Lot s.Sample}

variable (hp : 0 < g.size s.hub (s.shape A))
include ha hp

theorem Reads.opp (h : s.Reads x p) (k : s.Reads y q)
    (hg : g.Fits (s.shape A)) (i : s.Pair y x) :
    Opp (rev s.e) g p q := by
  have o := s.reads_origin ha
  refine ⟨⟨hg,fun hd => ?_⟩,⟨hg,fun hd => ?_⟩,fun hd => ?_⟩
  · rw [rate_size hd hg hp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((h.finite_iff o hd).mp (i.right _ hd))
  · rw [rate_rev hd,rate_size hd hg hp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((o.finite_iff k hd).mp (i.left _ hd))
  · rw [Q,rate_size hd hg hp,(h.zero_iff k hd).mp (i.paired _ hd),mul_one,
      ENNReal.toReal_ofReal hp.le]


theorem Reads.pair (h : s.Reads x p) (k : s.Reads y q)
    (hx : s.Near x) (hy : s.Near y)
    (i : Opp (rev s.e) g p q) : s.Pair y x := by
  have o := s.reads_origin ha
  refine ⟨hy,hx,fun d hd => (h.zero_iff k hd).mpr ?_,
    fun _ hd => (o.finite_iff k hd).mpr ((Good.origin i.fits).finite_row i.right hd hp),
    fun _ hd => (h.finite_iff o hd).mpr (i.left.finite_row (.origin i.fits) hd hp)⟩
  have e := i.one hp hd
  unfold Row.R at e
  rw [← ENNReal.ofReal_toReal (i.left.finite_row i.right hd hp),e,ENNReal.ofReal_one]

theorem Reads.aligned (h : s.Reads x p) (hg : g.Fits (s.shape A)) (i : s.Aligned x) :
    Aligned (rev s.e) g p := by
  obtain ⟨_,k⟩ := i
  obtain ⟨_,y⟩ := exists_reads k.near_left
  exact (h.opp ha hp y hg k).aligned

end SiteMap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
