module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed.Dye
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Octave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Frequencies
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Bridges

/-! A system of slot cuts and its weak reception tests. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


abbrev Voice := ∀ I w, (t.S I w).Cut


variable [Venue B] {t}

structure Steady (U : t.Voice) : Prop where
  lft_eq (I) {u w} : 0 ≤ u → u ≤ w → (t.lft I u w).push (U I w) = U I u
  rgt_eq (I) {u w} : 0 ≤ u → u ≤ w → (t.rgt I u w).push (U I w) = U I u

structure Smooth (U : t.Voice) (ρ : ℝ) : Prop extends Steady U where
  size (I) {w} : 0 ≤ w → rk (U I w) = t.mass I * ρ
  low : Thrifty t.Wide t.S U
  sub {I K w} : K ≤ I → 0 ≤ w → (t.resG I K w).push (U K w) ≤ U I w
  via {s : Span B} {I K w} : s.r ∈ t.split → 5 ≤ s.r.val → Cross s.r 1 I K s.a s.b → 0 ≤ w →
    (t.cross s.r I K w s.a s.b).push (s.sp (t.S K w) (U K w)) ≤ s.sp (t.S I w) (U I w)

abbrev feed (U : t.Voice) (s : Span B) (I w) :=
  (s.red.map (t.emit I w)).push (s.sp (t.S I w) (U I w))


abbrev lose (t : Cable B L) (I u w) := (t.slot I).rad t.p u w
abbrev shorten (t : Cable B L) (I u w) := (t.slot I).rad t.q u w

variable {U : t.Voice} {s : Span B} {u v w : ℝ}

lemma Steady.feed_tail (f : Steady U) (s : Span B) (I) (hu : 0 ≤ u) (k : u ≤ w) :
    (s.red.map (t.ender u w)).push (feed U s I w) ≤ feed U s I u := by
  have e := s.fill (f:=t.emit I w) (g:=t.ender u w) (h:=t.lose I u w) (j:=t.emit I u)
    (t.low I hu k)
  rw [←Mor.seq_push,e,Mor.seq_push]
  exact Mor.push_mono _ (s.move (f.rgt_eq I hu k).le)

lemma Steady.feed_head (f : Steady U) (rp : s.r=t.p) (I) (hu : 0 ≤ u) (k : u ≤ w) :
    (s.red.map (t.edge u w)).push (feed U s I w) = feed U s I u := by
  have e := s.fill (f:=t.emit I w) (g:=t.edge u w) (h:=t.shorten I u w) (j:=t.emit I u)
    (t.high I hu k)
  have d : Damped _ _ ((t.S I w).map (t.S I u) (t.shorten I u w)) _ _ _ :=
    t.law.damped I t.hq hu k
  rw [←Mor.seq_push,e,Mor.seq_push,
      s.sends_eq d.iso.monic (d.side _ s (by rw [rp]; exact t.apart.symm)).monic,f.lft_eq I hu k]
  exact mul_nonneg (add_nonneg (by linarith) (mul_pos I.pos (logPrime_pos _)).le) I.band.upper_pos.le

omit [Venue B] in
lemma restore (s : Span B) {X : B.R.C} (x : Mor X (s.red (t.T w).obj))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=w) (k : x ≫ₐ s.red.map (t.ender v w) = 0) :
    x ≫ₐ s.red.map (t.edge u w) ≫ₐ s.red.map (t.front u w) = x := by
  let a := s.red.map (t.edge u w)
  let b := s.red.map (t.ender v w)
  let f := s.red.map (t.front u w)
  have m : (bip.lift a b).IsIso := by
    rw [←AF.bipIso_lift]
    exact (s.red.map_isIso (t.zip hu hv e)).seq (IsoA.hom_isIso _)
  have fa : f ≫ₐ a = aid _ := by
    rw [←s.red.map_aid]
    exact s.paste ((t.eh hu (by linarith)).trans (Bundle.map_aid _).symm)
  have fb : f ≫ₐ b = 0 := by
    rw [←s.red.map_zero]
    exact s.paste ((t.et hu hv e.le).trans (Bundle.map_zero _ _).symm)
  apply m.monic.cancel.mp
  change (x ≫ₐ a ≫ₐ f) ≫ₐ _ = _
  change x ≫ₐ b = _ at k
  rw [bip.seq_lift,bip.seq_lift]
  simp [fa,fb,k]

structure Hears (t : Cable B L) (s : Span B) (I : Box L) (w : ℝ) : Prop where
  prime : s.r=t.p
  ordered : s.a ≤ s.b
  time : s.b-s.a ≤ I.lowerDepth t.p w

omit [Venue B] in
lemma Hears.longer {I} (d : t.Hears s I w) (k : w ≤ v) :
    t.Hears s I v :=
  ⟨d.prime,d.ordered,d.time.trans (mul_le_mul_of_nonneg_right
    (max_le_max (by linarith) le_rfl) I.band.lower_pos.le)⟩

omit [Venue B] in
lemma quiet {I} (hu : 0 ≤ u) (k : u ≤ w) (d : t.Hears s I (w-u)) :
    s.red.map (t.emit I w) ≫ₐ s.red.map (t.ender u w) = 0 := by
  have off : s.red.map (t.lose I u w) = 0 :=
    shutoff s (by rw [d.prime]; exact (t.law.damped I t.hp hu k).down)
      ((sub_nonneg.mpr d.ordered).trans d.time) d.ordered d.time
  rw [s.fill (h:=t.lose I u w) (j:=t.emit I u) (t.low I hu k),off,Mor.zero_seq]

abbrev sample (U : t.Voice) (s : Span B) (I u w) :=
  (s.red.map (t.ender u w)).push (feed U s I w)

lemma Steady.pad (f : Steady U) {I} (d : t.Hears s I w)
    (hu : 0 ≤ u) (uw : u ≤ w) (uv : u ≤ v) {z} (e : z = w+v-u) :
    (s.red.map (t.front u v)).push (sample U s I u w) = sample U s I v z := by
  have wz : w ≤ z := by linarith
  have vz : v ≤ z := by linarith
  have k := s.fill (f:=t.edge w z) (g:=t.ender u w)
    (h:=t.ender v z) (j:=t.edge u v) (t.ht hu uw uv (by linarith))
  have a : (s.red.map (t.emit I z) ≫ₐ s.red.map (t.ender v z)) ≫ₐ
      s.red.map (t.ender (v-u) v) = 0 := by
    rw [Mor.seq_assoc,s.paste (h:=t.ender _ _) (t.tt (by linarith) (by linarith) vz)]
    exact quiet (by linarith) (by linarith) (d.longer (by linarith))
  unfold sample
  rw [←f.feed_head d.prime I (hu.trans uw) wz,←Mor.seq_push (s.red.map (t.edge w z)),k]
  unfold feed
  rw [←Mor.seq_push (s.red.map (t.emit I z)),←Mor.seq_push,
      ←Mor.seq_assoc _ (s.red.map (t.ender v z)), Mor.seq_assoc _ (s.red.map (t.edge u v)),
      restore s _ hu (by linarith) (add_sub_cancel ..) a,Mor.seq_push]

omit [Venue B] in
lemma sample_trim (U : t.Voice) (s : Span B) (I)
    (hu : 0 ≤ u) (uv : u ≤ v) (vw : v ≤ w) :
    (s.red.map (t.ender u v)).push (sample U s I v w) = sample U s I u w := by
  rw [←Mor.seq_push,s.paste (h:=t.ender u w) (t.tt hu uv vw)]

omit [Venue B] in
lemma sample_self (U : t.Voice) (s : Span B) (I) (hu : 0 ≤ u) :
    sample U s I u u = feed U s I u := by
  have e : t.ender u u = aid _ :=
    (t.T u).map_injective _ ((t.ti hu).trans (Bundle.map_aid _).symm)
  rw [sample,e,AF.map_aid,Mor.aid_push]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
