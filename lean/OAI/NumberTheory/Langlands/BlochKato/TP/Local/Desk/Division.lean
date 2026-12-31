module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.TaylorStep
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Roof
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-! # Bounded division on plates -/

@[expose] public section

noncomputable section

/-! ## Flat marker plates -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk)

/-- x reference aperture. -/
def ref (x : Q) := D.w.l x.2

theorem ref_pos (x : Q) : 0 < D.ref x := D.w.l_pos _

/-- Flat ribbon slope at marker x:
so the frequency interval on intercept c becomes [-lo c, hi c]. -/
structure Plate (x : Q) (a : D.U) : Prop where
  hi : D.hi x a = -D.ref x
  lo : D.lo x a = 0

/-- Volume coefficient for the spectators to marker x. -/
def mulity (x : Q) (I : Band) (a c : D.U) :=
  D.A.rate D.w I {.inr x} a c

@[simp] theorem mulity_top (x I a c) (t : ℝ) :
    D.mulity x I a (c + t • D.top x) = D.mulity x I a c :=
  D.A.rate_add D.w ((on_mark (Finset.mem_singleton_self _) _).smul _) ..

@[simp] theorem mulity_bot (x I a c) (t : ℝ) :
    D.mulity x I a (c + t • D.bot x) = D.mulity x I a c :=
  D.A.rate_add D.w ((on_mark (Finset.mem_singleton_self _) _).smul _) ..

theorem mulity_scale (x : Q) (I : Band) (a c : D.U) (t : ℝ) (ht : 0 < t) :
    D.mulity x (I.scale t ht) a (t • c) = t⁻¹ * D.mulity x I a c := by
  simp [mulity,D.A.rate_scale]

variable {D} {x : Q} {I : Band} {a c : D.U}
namespace Plate
variable (hp : D.Plate x a)
include hp

theorem wide : D.A.wide D.w (.inr x) a = 0 := by
  change D.ref x + (D.hi x a + D.lo x a) = 0
  rw [hp.hi,hp.lo,add_zero,add_neg_cancel]

theorem dime (h : I.Pos) (c) :
    D.E.dime (D.B.ribbon I a c) = D.mulity x I a c * max (D.wid x c) 0 := by
  have hf : D.A.Flat D.w {.inr x} a := by
    intro i hi; rw [Finset.mem_singleton.mp hi]; exact hp.wide
  rw [D.exc.dime_ribbon h hf,Finset.prod_singleton]
  rfl

theorem gone (h : I.Pos) (hw : D.wid x c ≤ 0) :
    D.B.ribbon I a c = ⊥ := by
  refine (D.stone.tidy_bot.eq_of_le (D.B.ribbon_tidy D.E h ..) bot_le ?_).symm
  rw [hp.dime h,max_eq_right hw,mul_zero,D.E.dime_bot]

theorem cuts (h : I.Pos) : D.Cuts x I a := by
  intro c s t hst hs ht
  rw [sub_eq_add_neg,sub_eq_add_neg,← neg_smul t (D.top x),← neg_smul s (D.bot x)]
  let d := c + -t • D.top x
  let e := c + -s • D.bot x
  have hd := D.B.ribbon_tidy D.E h a d
  have he := D.B.ribbon_tidy D.E h a e
  refine ((hd.sup he).eq_of_le (D.B.ribbon_tidy D.E h a c) (sup_le
    (D.B.ribbon_mono le_rfl le_rfl (add_le_of_nonpos_right
      (smul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (D.top_nonneg x))))
    (D.B.ribbon_mono le_rfl le_rfl (add_le_of_nonpos_right
      (smul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (D.bot_nonneg x))))) ?_).ge
  have hwd : D.wid x d = s := by simp [d,hst]
  have hwe : D.wid x e = t := by simp [e,hst,add_comm s t]
  have hw : D.wid x (d ⊓ e) ≤ 0 := by
    rw [wid_eq,D.hi_inf,D.lo_inf]
    apply (add_le_add (min_le_left _ _) (min_le_right _ _)).trans
    simp [d,e]
    rw [wid_eq] at hst
    linarith
  have := hd.valuation he
  rw [← D.B.ribbon_inf D.closed, hp.gone h hw, D.E.dime_bot, zero_add] at this
  rw [this,hp.dime h,hp.dime h,hp.dime h,hwd,hwe,hst]
  rw [max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg hs ht)]
  simp [d,e,mul_add]

end Plate
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Taylor splitting on plates -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {p : Needle} {I : Band} {a c e : D.U} {w s : ℝ} {v : D.R}

theorem Ok.equivar (h : D.Ok v c) : D.E.Equivar (v * ·) :=
  fun _ _ => by rw [D.B.smul_mul D.E,h.fixed]

theorem mon_equivar (D : Desk) (p : Needle) (hs : 0 ≤ s) :
    D.E.Equivar (D.mon p s * ·) := (D.mon_ok p hs).equivar

theorem compact_divImage {L : AddSubgroup D.R} (hs : 0 ≤ s)
    (hl : D.E.Compact (L : Set D.R)) :
    D.E.Compact (D.divImage p s L : Set D.R) :=
  hl.image (D.mon_equivar p hs)

theorem close_ribbon (he : 0 ≤ e)
    (hv : ∀ ε : ℝ, 0 < ε → v ∈ D.B.ribbon I a (c + ε • e)) :
    v ∈ D.B.ribbon I a c := by
  refine D.closed.family he ?_
  intro ε hε
  simp only [add_assoc]
  exact hv _ hε

theorem close_ribbon_sup {L : AddSubgroup D.R} (hl : D.E.Compact (L : Set D.R))
    (he : 0 ≤ e) (hv : ∀ ε : ℝ, 0 < ε → v ∈ D.B.ribbon I a (c + ε • e) ⊔ L) :
    v ∈ D.B.ribbon I a c ⊔ L := by
  let u : {ε : ℝ // 0 < ε} := ⟨1,one_pos⟩
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨u⟩
  let M (t : {ε : ℝ // 0 < ε}) := (D.B.ribbon I a (c + t.val • e) : Set D.R) ×ˢ (L : Set D.R)
  have hm : Monotone M := fun i j h _ hy =>
    ⟨D.B.ribbon_mono le_rfl le_rfl (add_le_add le_rfl
      (smul_le_smul_of_nonneg_right (show i.val ≤ j.val from h) he)) hy.1,hy.2⟩
  have hd : Directed (· ⊇ ·) M := by
    intro i j
    rcases le_total i j with h|h
    · exact ⟨i,le_rfl,hm h⟩
    · exact ⟨j,hm h,le_rfl⟩
  have hc (t) : D.E.Compact (M t) :=
    D.stone.compact_prod D.stone (D.B.family_compact ..) hl
  have hh : v ∈ (fun z => z.1 + z.2) '' (⋂ t, M t) := by
    rw [(D.stone.prod D.stone).image_iInter D.stone Point.equivar_add hd hc]
    apply Set.mem_iInter.mpr
    intro t
    obtain ⟨x,hx,y,hy,h⟩ := AddSubgroup.mem_sup.mp (hv t.val t.property)
    exact ⟨(x,y),⟨hx,hy⟩,h⟩
  obtain ⟨z,hz,eq⟩ := hh
  exact AddSubgroup.mem_sup.mpr ⟨z.1,close_ribbon he (fun ε h => (Set.mem_iInter.mp hz ⟨ε,h⟩).1),
    z.2,(Set.mem_iInter.mp hz u).2,eq⟩

/-- Splitting into a short remainder and a high-order piece, with quotient witness. -/
theorem taylor (h : I.Pos) (hp : D.Plate p.x a) (hw : D.wid p.x c = w)
    (hs : 0 ≤ s) (hsw : s ≤ w) :
    D.B.ribbon I a c ≤
      D.B.ribbon I a (c + w • D.waste p + (s-w) • D.top p.x) ⊔
      D.divImage p s (D.B.ribbon I a (c + w • D.waste p - s • D.rod p)) := by
  intro v hv
  apply close_ribbon_sup (compact_divImage hs (D.B.family_compact ..)) (D.top_nonneg p.x)
  intro ε hε
  have := taylor_step (p := p) (hp.cuts h) hw hs hsw hε hv
  rwa [add_smul (s-w) ε (D.top p.x), ← add_assoc] at this

@[simp] theorem wid_rod (D : Desk) (p : Needle) : D.wid p.x (D.rod p) = 1 := by
  simp [wid_eq]

@[simp] theorem wid_waste (D : Desk) (p : Needle) : D.wid p.x (D.waste p) = 0 := by
  simp [wid_eq]

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Bounded division on plates -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {p : Needle} {x : Q} {I : Band} {a c : D.U}
  {s w L M : ℝ} {v : D.R}

theorem kill_roof (h : I.Pos) (hp : D.Plate x a)
    (hr : v ∈ D.roof x I a M) (hc : v ∈ D.curb x L) (hw : M + L ≤ 0) :
    v = 0 := by
  obtain ⟨c,hc,hc',hv⟩ := roof_curb hp.lo hr hc
  rw [hp.gone h (c := c) ((add_le_add hc hc').trans hw)] at hv
  exact hv

theorem kill_may (h : I.Pos) (hp : D.Plate p.x a) (hs : 0 ≤ s)
    (hr : v ∈ D.roof p.x I a M) (hv : v ∈ D.may p s L) (hw : M + L ≤ s) :
    v = 0 := by
  obtain ⟨u,hc,hr',rfl⟩ := may_roof hp.lo hs hr hv
  rw [kill_roof h hp hr' hc (by linarith), mul_zero]

theorem divImage_le (hp : D.Plate p.x a) (hc : D.lo p.x c ≤ L) :
    D.divImage p s (D.B.ribbon I a c) ≤ D.may p s L := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_divImage.mp hv
  exact D.may_mon p s (D.curb_mono _ hc (curb_ribbon hp.lo hu))

/-- Division with exact width reduction and explicit spectator cost. -/
theorem divide (h : I.Pos) (hp : D.Plate p.x a) (hw : D.wid p.x c = w) (hs : 0 ≤ s)
    (hv : v ∈ D.B.ribbon I a c) (hm : v ∈ D.may p s (D.lo p.x c)) :
    v ∈ D.divImage p s (D.B.ribbon I a (c + w • D.waste p - s • D.rod p)) := by
  rcases le_total w s with hws|hsw
  · rw [kill_may h hp hs ⟨c,le_rfl,hv⟩ hm (hw.trans_le hws)]
    exact AddSubgroup.zero_mem _
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp (taylor h hp hw hs hsw (p := p) hv)
  have hxm : x ∈ D.may p s (D.lo p.x c) :=
    (D.may p s _).add_mem_cancel_right (divImage_le hp (by simp) hy) |>.mp hm
  have hw' : D.hi p.x (c + w • D.waste p + (s-w) • D.top p.x) + D.lo p.x c ≤ s := by
    rw [wid_eq] at hw; simp; linarith
  rw [kill_may h hp hs ⟨_,le_rfl,hx⟩ hxm hw',zero_add]
  exact hy

/-- Taylor remainder of exact width s for vectors bounded by some boxes. -/
theorem remainder (h : I.Pos) (hp : D.Plate p.x a) (hs : 0 ≤ s)
    (hv : v ∈ D.curb p.x L) (hi : v ∈ D.B.part I) :
    ∃ u c, v-u ∈ D.may p s L ∧ D.wid p.x c = s ∧ D.lo p.x c = L ∧
      u ∈ D.B.ribbon I a c := by
  obtain ⟨c,hc,hv⟩ := curb_to_ribbon hp.lo hv hi
  let d := c + (L-D.lo p.x c) • D.bot p.x
  let e := d + max (s-D.wid p.x d) 0 • D.top p.x
  have he : D.lo p.x e = L := by simp [e,d]
  have hg : s ≤ D.wid p.x e := by
    simp [e]; linarith [le_max_left (s-D.wid p.x d) 0]
  have hr : v ∈ D.B.ribbon I a e := D.rmono
    ((show c ≤ d from le_add_of_nonneg_right
      (smul_nonneg (sub_nonneg.mpr hc) (D.bot_nonneg _))).trans
      (le_add_of_nonneg_right (smul_nonneg (le_max_right ..) (D.top_nonneg _)))) hv
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp (taylor h hp rfl hs hg (p := p) hr)
  refine ⟨x,_,?_,by simp,by simp [he],hx⟩
  rw [add_sub_cancel_left]
  exact divImage_le hp (by simp [he]) hy

theorem compact_may (h : I.Pos) (hp : D.Plate p.x a) (hs : 0 ≤ s) (c) :
    D.E.Compact ((D.B.ribbon I a c : Set D.R) ∩ D.may p s (D.lo p.x c)) := by
  let d := c + D.wid p.x c • D.waste p - s • D.rod p
  have he : (D.B.ribbon I a c : Set D.R) ∩ D.may p s (D.lo p.x c) =
      (D.B.ribbon I a c : Set D.R) ∩ D.divImage p s (D.B.ribbon I a d) :=
    Set.ext fun _ => ⟨fun hv => ⟨hv.1,divide h hp rfl hs hv.1 hv.2⟩,
      fun hv => ⟨hv.1,divImage_le hp (by simp [d]) hv.2⟩⟩
  rw [he]
  exact D.stone.inter (D.B.family_compact ..)
    (compact_divImage hs (D.B.family_compact ..))

theorem exists_plate (D : Desk) (x) : ∃ a, D.Plate x a :=
  ⟨-D.ref x • D.top x, by constructor <;> simp⟩

/-- Enlarge wires to plates (preserving the lower charge). -/
theorem wire_to_plate (D : Desk) (x) (I : Band) (c : D.U) :
    ∃ a d, D.Plate x a ∧ D.lo x d = D.lo x c ∧ D.B.wire I c ≤ D.B.ribbon I a d := by
  obtain ⟨a,h⟩ := D.exists_plate x
  refine ⟨a,I.hi • (-a ⊔ 0) + c,h,by simp [h.lo],?_⟩
  apply D.B.layer.level_le_family
  intro r hr
  rw [← add_assoc]
  refine le_add_of_nonneg_left (neg_le_iff_add_nonneg'.mp ?_)
  rw [← smul_neg]
  exact (smul_le_smul_of_nonneg_left le_sup_left (I.lo_nonneg.trans hr.1)).trans
    (smul_le_smul_of_nonneg_right hr.2 le_sup_right)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
