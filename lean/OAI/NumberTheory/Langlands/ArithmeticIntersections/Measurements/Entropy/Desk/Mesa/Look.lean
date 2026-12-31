module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Mesa
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Faces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Ram

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Plot

/-!
# A view gives a local test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter NumberField Thin Film
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

namespace Mesa

open Glass Zoom

def Uniform (m : Mesa) := Ram m.q m.e m.u

variable [VerticalSystem] [SaveAPI] [DigitLaws] (m : Mesa)
  {V : Venue} {L : Type} [Finite L] [Nonempty L] (w : View V) (s : Raster V L)


def stage : Plot where
  R := Cup (DigitRing w.p ((w.spectrum s).A 0)) m.O
  cuts i := cuts (w.spectrum s) 0 (V.aisle i) m.P.frame
  v := m.o.axis
  h := m.horiz
  apart := m.slant_ne
  tight i := tight ..
  shared i := shared _ _ _ _ _ (by simp [Apt.site]) (by simp [Apt.site])

def mark : Track (m.stage w s) where
  layer n := (varnish (w.emb m.P) n).toAddSubgroup
  init := varnish.init
  anti _ _ h _ := varnish.mono h
  mul := varnish.mul
  cut hz _ _ := varnish.cuts_preserve _ _ m.P.frame _ hz

def grade : Track (m.stage w s) where
  layer n := {
    carrier := {z | w.p = m.q → z ∈ level m.u n}
    add_mem' := fun hx hy h => add_mem (hx h) (hy h)
    zero_mem' := fun _ => zero_mem _
    neg_mem' := fun hx h => neg_mem (hx h) }
  init _ _ := level.init _
  anti _ _ h _ hx hp := level.mono h (hx hp)
  mul hx hy hp := level.mul (hx hp) (hy hp)
  cut hz _ _ hp := level.cuts_preserve _ _ m.P.frame _ (hz hp)

variable {w s} {Ω : Type} {x : L → Ω}

def printInk (home : w.Home s (info x)) : (Ω → m.O) →+* (m.stage w s).R :=
  (brush (w.spectrum s) home.range.held).comp {
    toFun := fun y => y ∘ Subtype.val
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }

variable (home : w.Home s (info x))

lemma print_margin (y : Ω → m.O) (i v) :
    Margin ((m.stage w s).cuts i) v 0 (m.printInk home y) ↔
      w.Face s (V.aisle i) v (info (y ∘ x)) := by
  refine (face (a := V.aisle i) home.range.held m.P.frame v (y ∘ Subtype.val)).trans
    (forall₂_congr fun _ _ => ?_)
  rw [atZero,w.sees_iff]
  rfl

lemma print_above (y : Ω → m.O) (i r) :
    (m.stage w s).Above i r (m.printInk home y) ↔
      w.Face s (V.aisle i) (-m.slant r) (info (y ∘ x)) :=
  m.print_margin home y _ _

lemma print_below (y : Ω → m.O) (i r) :
    (m.stage w s).Below i r (m.printInk home y) ↔
      w.Face s (V.aisle i) (m.slant r) (info (y ∘ x)) :=
  m.print_margin home y _ _

lemma panel (y : Ω → m.O) (a b : Bar) (n) :
    (m.stage w s).bandCut a b (m.printInk home y) ∈ (m.mark w s).layer n ↔
      ∀ q, m.o.v q ∈ Set.Ioo (a:ℝ) b → w.depth s (w.beam m.P n) (y ∘ x) q = ⊤ := by
  refine (paint_tag (t := 0) (x := Set.rangeFactorization x) (w.spectrum s) V.ap m.P.frame
    (band m.o.axis a b) (w.emb m.P) n (y ∘ Subtype.val)).trans (forall_congr' fun q => ?_)
  rw [mem_band,m.o.inner_axis]
  change (_ → _) ↔ (_ → w.depth _ _ ((y ∘ Subtype.val) ∘ Set.rangeFactorization x) _ = _)
  rw [w.depth_comp _ _ home.range]
  rfl

lemma print_tag (y : Ω → m.O) (l h n) :
    (m.mark w s).Tag l h n (m.printInk home y) ↔
      w.Tag s m.P m.o l h n (y ∘ x) := by
  simp only [Track.Tag,m.panel]
  constructor
  · intro k
    refine ⟨home.comp y,fun q hq _ => ⟨home.comp y,?_⟩⟩
    obtain ⟨a,ha,ha'⟩ := Bar.between (max_lt hq.1 hq.2.1)
    obtain ⟨b,hb,hb'⟩ := Bar.between hq.2.2
    obtain ⟨ha,hal⟩ := max_lt_iff.mp ha
    rw [k a b ha hal (ha'.trans hb) hb' q ⟨ha',hb⟩]; exact le_top

  · intro k _ _ ha hal _ hb q hq
    refine ENNReal.eq_top_of_forall_nnreal_le fun d => ?_
    simpa using (k.deep ⟨ha.trans hq.1,hal.trans hq.1,hq.2.trans hb⟩ (d:ℝ)).bound

variable (ram : m.Uniform)
include ram

omit [VerticalSystem] [SaveAPI] [DigitLaws] in
lemma uniform_at {p : Nat.Primes} (hp : p = m.q) : Ram p m.e m.u := hp.symm ▸ ram

lemma print_short {y : Ω → m.O} {n} (hp : w.p = m.q)
    (level : (m.grade w s).At (m.e*n) (m.printInk home y))
    (width : ∀ j k : Set.range x, ∀ i,
      (m.P.frame.coord (y j.val) i - m.P.frame.coord (y k.val) i).natAbs < w.p.val^n) :
    w.Quiet s m.o (info (y ∘ x)) := by
  have hv : m.o.axis ≠ 0 := norm_ne_zero_iff.mp (by simp)
  obtain ⟨r,hr,h⟩ := short (a := V.ap) (y := y ∘ Subtype.val) (m.uniform_at ram hp)
    home.range.held m.P.frame hv n (fun a b ha hb => level a b ha hb hp) width
  rw [atZero] at h
  exact (home.comp y).quiet hr ((w.sees_iff ..).mpr h)

lemma print_quiet (y : Ω → m.O) :
    (m.grade w s).Hush (m.printInk home y) ↔
      (w.p = m.q → w.Quiet s m.o (info (y ∘ x))) := by
  constructor
  · intro k hp
    obtain ⟨n,hn⟩ := finite_width m.P.frame
      (y ∘ (Subtype.val : Set.range x → Ω)) w.p
    exact m.print_short home ram hp (k _) hn
  · intro k n a b ha _ hp
    obtain ⟨r,hr,h⟩ := (k hp).short
    exact hushed (a := V.ap) (v := m.o.axis) (y := y ∘ Subtype.val)
      (m.uniform_at ram hp) home.range.held m.P.frame hr
      (by rw [atZero]; exact h.held) a b ha n

omit ram in
lemma print_const (z : m.O) :
    m.printInk home (fun _ => z) = (oil _ z :
      Cup (DigitRing w.p ((w.spectrum s).A 0)) m.O) :=
  paint_const (w.spectrum s) home.range.held z

def exhibit (back : w.Face s V.ap (-m.o.axis) (info x)) :
    Exhibit (m.stage w s) m.params Ω where
  ev := m.printInk back.home
  positive y := (m.print_margin ..).mpr (back.mono (info_map_le x y))
  scalar _ _ _ := by
    rw [m.print_const]
    exact scalar (w.spectrum s) V.ap m.P.frame ..
  also_high {_} := by rw [m.print_above,m.print_above]; exact m.also_high _
  bc_left {y _} hr := by
    rw [m.print_above,m.print_below]
    exact m.bc_left (back.mono (info_map_le x y)) hr

  bc_right {_ _} := by rw [m.print_below,m.print_below]; exact (m.bc_right _).mp
  recode {_ _ y} h f := (m.print_margin ..).mpr (((m.print_margin ..).mp h).mono
    (info_map_le (y ∘ x) f))
  tag := m.mark w s
  level := m.grade w s
  recode_quiet {y} h f := (m.print_quiet _ ram _).mpr fun hp =>
    ((m.print_quiet _ ram _).mp h hp).mono (info_map_le (y ∘ x) f)
  digits n {y} hy k := (m.print_quiet _ ram _).mpr fun hp =>
    m.print_short _ ram hp k (by
      intro j l i
      rw [hp]
      change ∀ j, m.P.frame.InBox (m.q.val^n) (y j) at hy
      have a := hy j.val i
      have b := hy l.val i
      omega)
  uniformizer z n := by
    rw [m.print_const]
    exact forall_congr' fun hp => level.shift (m.uniform_at ram hp) m.P.frame z n
  prime_level hp := by
    rw [show m.params.p = w.p.val from congrArg Subtype.val hp.symm]
    exact level.prime (m.uniform_at ram hp)
  root n h k hp := by
    rw [show m.params.p = w.p.val from congrArg Subtype.val hp.symm] at k
    exact level.root (m.uniform_at ram hp) m.P.frame _ n (h hp) (k hp)

lemma look : m.Look V := by
  intro Ω L _ _ w s x hx
  let t : Test m.params Ω :=
    ⟨⟨m.stage w s,Ultrafilter.of atTop,Ultrafilter.of_le _⟩,m.exhibit ram hx,
      fun {u v} a b => (m.print_quiet hx.home ram _).mpr fun hp =>
        (((m.print_quiet hx.home ram u).mp a hp).sup ((m.print_quiet hx.home ram v).mp b hp)).mono
          ((info_le_sup ..).mpr fun _ _ e f => congrArg₂ (· * ·) e f)⟩
  refine ⟨t, ?_,fun y => (t.hush y).trans (m.print_quiet hx.home ram y),
    fun a b n y => (t.tagged ..).trans (m.print_tag hx.home y a b n)⟩
  rintro ⟨i,(_|_),r⟩ y
  · rw [m.slant_plus,View.face_mul m.pos]
    exact (t.lower i r y).trans (m.print_below hx.home ..)
  · rw [m.slant_minus,View.face_mul m.pos]
    exact (t.upper i r y).trans (m.print_above hx.home ..)

end Mesa

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
