module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Separation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Splits

/-!
# Presentations and price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open Mat hiding pull pull_one
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

variable {g l : Lot J} {e : Axis}
open Band Plane

namespace Hub.Split

variable {i : Mat B A K} {p : Mat C B K} (h : m.Split i p)
include h

theorem fits (hb : g.Fits B) : g.Fits (A+C) := by
  obtain ⟨_,_,h⟩ := h; exact h.frame.symm.fits hb

theorem left (hb : g.Fits B) : g.Fits A :=
  (h.fits hb).left

theorem right (hb : g.Fits B) : g.Fits C :=
  (h.fits hb).right

theorem size (hb : g.Fits B) :
    g.size m B = g.size m A + g.size m C := by
  rw [← Lot.size_add (h.left hb) (h.right hb)]
  obtain ⟨_,_,h⟩ := h; exact h.frame.size g

theorem pushes (x : Plane m B) :
    push p (sheet x) = sheet (act p x) := by
  obtain ⟨_,_,h⟩ := h; exact push_sheet x h.hp.limited h.hj.limited h.pj

end Hub.Split


/-- Projected aligned plane. -/
structure Frayed (e : Axis) (g : Lot J) (x : Plane m A) : Prop where
  out : ∃ B : Shape J, ∃ z : Plane m (A+B), Aligned e g z ∧ act (fst A B K) z = x

variable {p q : Plane m A} {u : Plane m B}

namespace Frayed

theorem of_split (h : Aligned e g u)
    {i : Mat B C K} {a : Mat A B K} (s : m.Split i a) :
    Frayed e g (act a u) := by
  obtain ⟨_,_,s⟩ := s
  exact ⟨⟨C,_,h.basis s.swap.frame.symm.basis,by simp⟩⟩

theorem proj (h : Frayed e g u)
    {i : Mat B C K} {a : Mat A B K} (s : m.Split i a) :
    Frayed e g (act a u) := by
  obtain ⟨D,x,hx,rfl⟩ := h.out
  obtain ⟨_,s⟩ := (m.split_right B D).proj s
  rw [act_act]
  exact of_split hx s

theorem basis (h : Frayed e g p)
    {a : Mat B A K} {b} (ha : m.Basis a b) :
    Frayed e g (act a p) := by
  obtain ⟨C,x,hx,rfl⟩ := h.out
  exact ⟨⟨C,_,hx.basis (ha.bidi (m.frame_one C).basis),by simp⟩⟩

theorem shift (h : Frayed e g p) (c) : Frayed e g (shift c p) := by
  obtain ⟨C,x,hx,rfl⟩ := h.out; exact ⟨⟨C,_,hx.shift c,by simp⟩⟩


theorem full (h : Frayed e g p) : Full e g p := by
  obtain ⟨_,_,hx,rfl⟩ := h.out; exact hx.full.fst

theorem fits (h : Frayed e g p) : g.Fits A := h.full.fits

theorem sum (h : Frayed e g p) (k : Frayed e g u) :
    Frayed e g (p.sum u) := by
  obtain ⟨C,x,hx,rfl⟩ := h.out
  obtain ⟨D,y,hy,rfl⟩ := k.out
  rw [← bidi_sum]
  exact of_split (hx.sum hy) ((m.split_right A C).bidi (m.split_right B D))

theorem ten (h : Frayed e g p) (k : Frayed e l u) :
    Frayed e (g*l) (p.ten u) := by
  obtain ⟨C,x,hx,rfl⟩ := h.out
  obtain ⟨D,y,hy,rfl⟩ := k.out
  obtain ⟨_,s⟩ := (m.split_right A C).kronProj (m.split_right B D)
  rw [← kron_ten]
  exact of_split (hx.ten hy) s

end Frayed

theorem Aligned.frayed (h : Aligned e g p) : Frayed e g p := by
  simpa using Frayed.of_split h (m.frame_one A).splitProj

/-- Market value declaration: a projected plane restricted to a split summand. -/
structure Bid (e : Axis) (g : Lot J) (x : Band m A) (b : ℝ) : Prop where
  out : ∃ C : Shape J, ∃ z : Plane m (A+C), Frayed e g z ∧
    pull (inl A C K) (sheet z) = x ∧ V e g z - V e g (act (snd A C K) z) = b


/-- A presentation. -/
def Ready (e : Axis) (g : Lot J) (x : Band m A) := ∃ b, Bid e g x b

/-- Its value (in total units). -/
def bill (e : Axis) (g : Lot J) (x : Band m A) :=
  Classical.epsilon (Bid e g x)

variable {x y : Band m A} {z : Band m B} {b c : ℝ}

theorem Bid.ready (h : Bid e g x b) : Ready e g x := ⟨_,h⟩
theorem Ready.bid (h : Ready e g x) : Bid e g x (bill e g x) :=
  Classical.epsilon_spec h
theorem Ready.fits (h : Ready e g x) : g.Fits A := by
  obtain ⟨_,_,hp,_⟩ := h.bid.out; exact hp.fits.left

theorem Ready.out (h : Ready e g x) :
    ∃ C : Shape J, ∃ z : Plane m (A+C), Frayed e g z ∧
      pull (inl A C K) (sheet z) = x := by
  obtain ⟨C,z,hz,e,_⟩ := h.bid.out
  exact ⟨C,z,hz,e⟩

namespace Bid

private theorem mono_core {p : Plane m (A+B)} {q : Plane m (A+C)}
    (hp : Full e g p) (hq : Full e g q)
    (h : pull (inl A B K) (sheet p) ≤ pull (inl A C K) (sheet q)) :
    V e g p + V e g (act (snd A C K) q) ≤ V e g q + V e g (act (snd A B K) p) := by
  obtain ⟨a,hla,eqa,hle⟩ := lift p q (m.limited_fst A B) fst_inl
    (m.limited_inl ..) (m.limited_inl ..) h


  let w := q.sum (act (snd A B K) p)
  let b := a ◆ inr A B K
  let T := Mat.block 1 b 0 (-1 : Mat B B K) (A:=A+C) (B:=A+C)
  have k : m.Basis T T := (hla.mm (m.limited_inr ..)).shear
  have ha := hp.fits.left
  have hb := hp.fits.right
  have hc := hq.fits.right
  have hw : Full e g w := hq.sum hp.snd
  let s := act T w
  have hs : Full e g s := hw.basis k
  have vs : V e g s = V e g q + V e g (act (snd A B K) p) :=
    (hw.V_invol k).trans (hq.V_sum hp.snd)
  let i := bidi (inl A C K) (1 : Mat B B K)
  have hi : act i p ≤ s := by
    apply (k.act_le ..).mp
    rw [act_act]
    have ti : T ◆ i = rows a (-snd A B K) := by
      apply ext_rows <;> apply ext_cols <;> simp [T,i,b,eqa]
    rw [ti]
    exact (le_sum ..).mpr ⟨by simpa,by simp⟩

  let r := snd A C K ◆ fst (A+C) B K
  have hf : Full e g (act r s) := by
    rw [← act_act]; exact hs.fst.snd
  have hq' : act (inl _ B K) q ≤ s := by
    apply (k.act_le ..).mp
    rw [act_act, show T ◆ inl _ B K = inl _ B K by apply ext_rows <;> simp [T]]
    exact le_sup_left
  have hlo := act_mono r hq'
  rw [act_act,show r ◆ inl _ B K = snd A C K by simp [r]] at hlo
  rw [← vs]
  refine (add_le_add le_rfl (hq.snd.le hf hlo)).trans ?_
  refine V_triangle hs hp ?_ ((m.ok_snd ..).mm (m.ok_fst ..)) ?_ hi hf ?_
  · exact origin_le_act ((m.ok_inl ..).bidi (m.ok_one _)) (by simp [i,bidi_mm])
  · simp [i,r]
  · rw [Lot.size_add hq.fits hb,Lot.size_add ha hc,Lot.size_add ha hb]; ring

theorem mono (hx : Bid e g x b) (hy : Bid e g y c) (h : x ≤ y) : b ≤ c := by
  obtain ⟨B,p,hp,rfl,rfl⟩ := hx.out
  obtain ⟨C,q,hq,rfl,rfl⟩ := hy.out
  linarith [mono_core hp.full hq.full h]

theorem value (h : Bid e g x b) : bill e g x = b :=
  (h.ready.bid.mono h le_rfl).antisymm (h.mono h.ready.bid le_rfl)

end Bid


theorem Hub.Basis.sheet_push {a : Mat B A K} {b} (ha : m.Basis a b) (p : Plane m A) :
    sheet (act a p) = push a (sheet p) := (push_sheet _ ha.ha ha.hb ha.ab).symm

theorem Hub.Basis.sheet_pull {a : Mat B A K} {b} (ha : m.Basis a b) (p : Plane m A) :
    sheet (act a p) = pull b (sheet p) := by rw [ha.sheet_push,ha.symm.pull_eq]

namespace Frayed

theorem bid_pull (h : Frayed e g u)
    {i : Mat B A K} {a : Mat C B K} (s : m.Split i a) :
    Bid e g (pull i (sheet u)) (V e g u - V e g (act a u)) := by
  obtain ⟨_,_,s⟩ := s
  refine ⟨⟨C,_,h.basis s.frame.symm.basis, ?_,?_⟩⟩
  · rw [s.frame.symm.basis.sheet_pull,pull_pull,cols_inl]
  · rw [h.full.V_frame s.frame.symm,act_act,snd_rows]

private theorem v_empty (p : Plane m 0) : V e g p = 0 := by
  have z : (0 : Shape J).card = 0 := by ext; simp [Shape.card]
  simpa only [p.null z,(base m 0).null z] using (V_base (e:=e) (m:=m) g.fits_zero)

theorem bid (h : Frayed e g p) : Bid e g (sheet p) (V e g p) := by
  simpa only [pull_one,v_empty,sub_zero] using h.bid_pull (m.frame_one A).splitIncl


theorem ready (h : Frayed e g p) : Ready e g (sheet p) := h.bid.ready

theorem value (h : Frayed e g p) : bill e g (sheet p) = V e g p := h.bid.value

end Frayed

namespace Ready

theorem mono (hx : Ready e g x) (hy : Ready e g y) (h : x ≤ y) :
    bill e g x ≤ bill e g y := hx.bid.mono hy.bid h

theorem restrict (hz : Ready e g z)
    {i : Mat B A K} {a : Mat C B K} (s : m.Split i a) :
    Ready e g (pull i z) := by
  obtain ⟨D,u,hu,rfl⟩ := hz.out
  obtain ⟨_,k⟩ := s.incl (m.split_left B D)
  rw [pull_pull]
  exact (hu.bid_pull k).ready


theorem proj_bid (hz : Ready e g z)
    {i : Mat B A K} {a : Mat C B K} (s : m.Split i a) :
    Bid e g (push a z) (bill e g z - bill e g (pull i z)) := by
  obtain ⟨D,u,hu,rfl⟩ := hz.out
  have k : m.Split (inl B D K ◆ i) (bidi a (1 : Mat D D K)) := by
    obtain ⟨_,_,h⟩ := s
    have eq : bidi a (1 : Mat D D K) = rows (a ◆ fst B D K) (snd B D K) := by
      apply ext_rows <;> simp
    rw [eq]; exact (h.incl (m.parts_left B D)).split
  have hv := hu.proj k
  rw [(hu.bid_pull (m.split_left B D)).value,pull_pull,(hu.bid_pull k).value]
  rw [cross_inl,k.pushes]
  convert hv.bid_pull (m.split_left C D) using 1
  rw [act_act,snd_bidi,one_mm]
  ring

theorem proj (hz : Ready e g z)
    {i : Mat B A K} {a : Mat C B K} (s : m.Split i a) :
    Ready e g (push a z) := (hz.proj_bid s).ready

theorem grade (hz : Ready e g z)
    {i : Mat B A K} {a : Mat C B K} (s : m.Split i a) :
    bill e g (pull i z) + bill e g (push a z) = bill e g z := by
  rw [(hz.proj_bid s).value]; ring


theorem blocks (hx : Ready e g x) (hz : Ready e g z) :
    Ready e g (blockSum x z) := by
  obtain ⟨C,p,hp,rfl⟩ := hx.out
  obtain ⟨D,q,hq,rfl⟩ := hz.out
  rw [← pull_bidi,← sheet_sum]
  exact (hp.sum hq).ready.restrict ((m.split_left A C).bidi (m.split_left B D))

theorem value_blocks (hx : Ready e g x) (hz : Ready e g z) :
    bill e g (blockSum x z) = bill e g x + bill e g z := by
  simpa using ((hx.blocks hz).grade (m.split_left A B)).symm

/-- Value shift by transformation: specify it by effect on base. -/
theorem bid_push (hx : Ready e g x)
    {a : Mat B A K} {r} (ha : m.Basis a r) :
    Bid e g (push a x) (bill e g x + V e g (act a (base m A))) := by
  obtain ⟨C,p,hp,rfl⟩ := hx.out
  have k := ha.bidi (m.frame_one C).basis
  rw [cross_inl,← k.sheet_push, (hp.bid_pull (m.split_left A C)).value]
  convert (hp.basis k).bid_pull (m.split_left B C) using 1
  rw [act_act,snd_bidi,one_mm, (hp.full.at_basis k).value,tr_bidi,tr_one]
  rw [← sum_base,bidi_sum,act_one]

  have hc := hp.fits.right
  rw [((Full.origin (ha.fits hx.fits)).basis ha.tr).V_sum (.origin hc),
    ((Full.origin hx.fits).at_basis ha).value,V_base hx.fits,V_base hc]
  ring

theorem basis (hx : Ready e g x)
    {a : Mat B A K} {r} (ha : m.Basis a r) :
    Ready e g (push a x) := (hx.bid_push ha).ready

theorem value_frame (hx : Ready e g x)
    {a : Mat B A K} {r} (ha : m.Frame a r) :
    bill e g (push a x) = bill e g x := by
  rw [(hx.bid_push ha.basis).value,ha.act_base,V_base (ha.fits hx.fits),add_zero]

theorem value_invol (hx : Ready e g x)
    {a : Mat A A K} (ha : m.Basis a a) :
    bill e g (push a x) = bill e g x := by
  rw [(hx.bid_push ha).value,(Full.origin hx.fits).V_invol ha,V_base hx.fits,add_zero]

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
