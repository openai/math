module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Notes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Console.Stride


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

def thread (p : Nat.Primes) := Bow.graph (magnify p) 1 (1 : Center p) 0

lemma thread_d (n) : (thread p).d n = N p n := rfl
lemma thread_apply (n x y) : (thread p).apply n x y = x ^ N p n - y := by
  simp [thread,Bow.apply,magnify]

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

namespace Window

variable (W : Window p C)

/-- Amplified original console. -/
abbrev desk (u : Ori) := W.pad (orig u)

/-- Loose forward jump through depth w, for displacement range [lo,hi]. -/
def Step (V E : Subobject W.room) (a : CpInt p) (T : End W.room) (lo hi w : ℝ) :=
  ∀ u : Ori, (W.desk u).Stride V E (fixedCenter a).val T lo hi w

lemma Step.apply {W : Window p C} {V a T lo hi w} (step : W.Step V ⊥ a T lo hi w)
    {u : Ori} {I J : NonemptyInterval ℝ} (hI : I ≤ u.span) (hj : J ≤ u.span)
    (hw : J.length ≤ w) (hl : J.fst ≤ I.fst + lo) (hr : I.snd + hi ≤ J.snd)
    {f} (hf : f ∈ V) (hb : f ∈ (W.desk u).band I) :
    (W.desk u).shift J ❯ f - T ❯ f ∈ (W.desk u).van (fixedCenter a).val w := by
  simpa [sub_act] using step u hI hj hw hl hr (mem_inf.mpr ⟨hf,hb⟩)

def sheet (z u : Ori) : Plane W := ⟨aux z,orig u,by simp⟩


variable (z u : Ori)

lemma thread_scale (n) :
    (W.sheet z u).x.σ p n * N p n = (W.sheet z u).y.σ p n := by
  simp only [sheet,aux_σ,orig_σ]
  rw [mul_comm,N_cool]

lemma thread_homog : (W.sheet z u).Homog (thread p) 1 :=
  (W.sheet z u).homog_graph _ _ _ zero_le_one
    (fun n => by rw [one_mul,Nat.cast_one,mul_one]; exact (W.thread_scale _ _ _).symm)

lemma thread_zone (a r) :
    W.powerOrder z a r ≤ (W.sheet z u).test
      ((W.sheet z u).region (thread p) (.root (fixedCenter a)) 1 1) r := by
  let P := W.sheet z u
  suffices P.order (.rod (powerRod a)) r ≤ _ by rwa [P.order_rod] at this
  refine P.test_mono (Eventually.of_forall fun n x y e => ?_) le_rfl
  simp only [Plane.region,thread_d,thread_apply,Rod.root_d,Rod.root_apply,Nat.cast_one,
    one_mul,mul_one,W.thread_scale] at e
  simp only [Plane.orderZone,P,Bow.d,Bow.apply,powerRod_d,powerRod_apply,W.thread_scale]
  refine ⟨?_, ((fixedCenter a).bound n).sub_iff.mp (e.2.mono (Track.σ_pos ..).le)⟩
  simpa only [sub_add_sub_cancel] using! e.1.add e.2


abbrev returnTo := (W.sheet z u).remainder (thread p) 1

variable {f : El W.room}

lemma return_van {a w d} (hf : f ∈ (W.sheet z u).total 1 u.aperture)
    (hv : f ∈ W.powerOrder z a (w+d)) :
    W.returnTo z u d ❯ f ∈ (W.desk u).van (fixedCenter a).val w := by
  let v := (W.thread_homog z u).toValid
  let l := v.full (.root (fixedCenter a))
  exact (l.vanY _).get (v.remainder_full ..)
    ((v.forces d hf ((l.test ..).gives (mem_of_le (W.thread_zone z u ..) hv))).and
      ((l.degX _).gives (v.remainder_low ..)))
    (fun _ _ h => by linarith [h.1,h.2])

variable {lo hi d : ℝ} {I J : NonemptyInterval ℝ}

lemma return_band (hj : J ≤ u.span)
    (hl : J.fst ≤ I.fst + lo) (hr : I.snd + hi ≤ J.snd)
    (hy : f ∈ (W.desk u).band I) (hx : f ∈ (W.deck z).deg hi)
    (hv : f ∈ (W.deck z).van 0 (lo+d)) :
    W.returnTo z u d ❯ f ∈ (W.desk u).band J := by
  let P := W.sheet z u
  let l := P.mono
  have wz := P.homog_zero zero_le_one
  have v := W.thread_homog z u
  rw [Console.band_eq,FM.mem_inf] at hy
  have ht := P.mem_total zero_le_one hx hy.1 (M := J.snd) (by linarith)
  have hf := mem_of_le (P.total_mono _ hj.2) ht

  have ha := (l.initial wz (J.fst+d)).get (mem_top _)
    (((l.vanX _).gives hv).and ((l.vanY _).gives hy.2))
    (fun _ _ h => by linarith [h.1,h.2])
  rw [Console.band_eq,FM.mem_inf]
  refine ⟨mem_of_le (P.total_le_degY zero_le_one _) (v.remainder_total ht d),?_⟩
  let l' := v.full (.root 0)
  exact (l'.vanY _).get (v.remainder_full ..)
    ((v.forces d hf ((l'.initial v _).gives ha)).and
     ((l'.degX _).gives (v.remainder_low ..)))
    (fun _ _ h => by linarith [h.1,h.2])


/-- Allow comparison after quotienting by a stable error space
(to be the multiples of ξ). -/
structure Safe (E : Subobject W.room) : Prop where
  desk (v) : (W.desk v).Stable E
  deck (v) : (W.deck v).Stable E
  res (v R d) : Pres (W.res (aux v) R d) E
  back (v u d) : Pres (W.returnTo v u d) E

lemma safe_bot : W.Safe ⊥ := by
  have h : ∀ b : End W.room, Pres b ⊥ := by intro b f; simp +contextual
  exact ⟨fun _ _ _ => h _,fun _ _ _ => h _,fun _ _ _ => h _,fun _ _ _ => h _⟩

variable {E : Subobject W.room}

lemma sheet_total
    (hr : I.snd + hi ≤ u.aperture)
    (hy : f ∈ (W.desk u).band I) (hx : f ∈ (W.deck z).deg hi) :
    f ∈ (W.sheet z u).total 1 u.aperture := by
  rw [Console.band_eq,FM.mem_inf] at hy
  exact (W.sheet z u).mem_total zero_le_one hx hy.1 (by linarith)

lemma return_quotient (safe : W.Safe E)
    (hr : I.snd + hi ≤ u.aperture)
    (hy : f ∈ (W.desk u).band I) (hx : f ∈ (W.deck z).deg hi)
    {a w} (hv : f ∈ W.powerOrder z a (w+d) ⊔ E) :
    W.returnTo z u d ❯ f ∈ (W.desk u).van (fixedCenter a).val w ⊔ E := by
  -- The residue splits off the error, while preserving both degree bounds.
  let R := W.res (aux z) (powerRod a) (w+d)
  have he : R ❯ f ∈ E := by
    obtain ⟨x,hx',y,hy',rfl⟩ := FM.mem_sup.mp hv
    rw [map_add, (W.res_zero ..).mpr hx', zero_add]
    exact safe.res _ _ _ hy'
  have sp := W.res_spec (aux z) (powerRod a) (w+d) f
  have ht : R ❯ f ∈ (W.sheet z u).total 1 u.aperture := by
    refine W.sheet_total z u hr ((W.res_central _ _ _ (by simp)).band hy) ?_
    rcases le_total (w+d) hi with h | h
    · exact mem_of_le ((W.deck z).deg_mono h) sp.1
    rw [W.res_unique _ _ _ (mem_of_le ((W.deck z).deg_mono h) hx) (by simp)]
    exact hx
  rw [← sub_add_cancel f (R ❯ f),map_add]
  exact Subobject.add_mem _
    (mem_of_le le_sup_left
      (W.return_van z u (Subobject.sub_mem _ (W.sheet_total z u hr hy hx) ht) sp.2))
    (mem_of_le le_sup_right (safe.back _ _ _ he))

lemma return_compare (safe : W.Safe E)
    (hr : I.snd + hi ≤ u.aperture) (hd : d ≤ hi)
    (hb : f ∈ (W.desk u).band I) (hf : f ∈ (W.deck z).deg hi)
    {g} (hy : g ∈ (W.desk u).band I) (hx : g ∈ (W.deck z).deg d)
    {a w} (hv : f - g ∈ W.powerOrder z a (w+d) ⊔ E) :
    W.returnTo z u d ❯ f - g ∈ (W.desk u).van (fixedCenter a).val w ⊔ E := by
  have hx' := mem_of_le ((W.deck z).deg_mono hd) hx
  have hg := W.sheet_total z u hr hy hx'
  have h := W.return_quotient z u safe hr (Subobject.sub_mem _ hb hy) (Subobject.sub_mem _ hf hx') hv
  rwa [map_sub,returnTo,(W.thread_homog z u).remainder_fix hg hx] at h


lemma desk_band (I) : (W.deck z).Stable ((W.desk u).band I) :=
  fun _ ha _ hf => (W.pad_separate (W.sheet z u).sep ha).band hf

lemma desk_van (c r) : (W.deck z).Stable ((W.desk u).van c r) :=
  fun _ ha _ hf => (W.pad_separate (W.sheet z u).sep ha).van hf

lemma step_via (safe : W.Safe E) (A : End W.room)
    (ha : ∀ u, (W.desk u).Central A)
    {V} (hs : (W.deck z).Stable V) (hd : 0 < d) (hd' : d ≤ hi)
    {T} (ht : ∀ u, (W.desk u).Central T) (hz : (W.deck z).Central T)
    {a w} (h : ∀ ⦃f⦄, f ∈ V → f ∈ (W.deck z).deg d →
      A ❯ f ∈ (W.deck z).deg hi ∧
      A ❯ f ∈ (W.deck z).van 0 (lo+d) ∧
      A ❯ f - f ∈ W.powerOrder z 1 (w+d) ⊔ E ∧
      A ❯ f - T ❯ f ∈ W.powerOrder z a (w+d) ⊔ E) :
    W.Step V E a T lo hi w := by
  intro u I J _ hj hw hl hr
  have hc := W.pad_separate (W.sheet z u).sep.symm ((W.desk u).shift_mem J)
  refine Console.test_sends (hs.inf (W.desk_band z u I)) ((W.desk_van z u ..).sup (safe.deck z)) hd
    (fun _ hb => (hc _ hb).sub_left (hz _ hb)) ?_
  intro x hx hd
  obtain ⟨hx,hy⟩ := FM.mem_inf.mp hx
  obtain ⟨h1,h2,h3,h4⟩ := h hx hd

  have hb := (ha u).band hy
  have hg := W.return_band z u hj hl hr hb h1 h2
  have hr := hr.trans hj.2
  have he := W.return_compare z u safe hr hd' hb h1 hy hd h3
  have hs := (safe.desk u).shift_sub (x := x) hj hg
    (mem_of_le (sup_le_sup_right ((W.desk u).van_anti _ hw) _)
      (by simpa using! Subobject.neg_mem _ he))
  rw [sub_act,← sub_add_sub_cancel _ (W.returnTo z u _ ❯ (A ❯ x))]
  exact Subobject.add_mem _ (mem_of_le le_sup_right hs)
    (W.return_compare z u safe hr hd' hb h1 ((ht u).band hy) (hz.deg hd) h4)

end Window

namespace Dial.Medium

variable {D : Dial p} {z : Ori} (m : D.Medium z) {W : Window p C}
   {V : Subobject W.room} {d lo hi w : ℝ}

lemma writer (fast : D.Fast W V)
    (hd : d ≤ D.s) (hl : lo + d ≤ D.gain)
    (hr : d + D.cost ≤ hi) (hw : w + d ≤ D.gain - W.D)
    {f} (hf : f ∈ V) (hx : f ∈ (W.deck z).deg d) :
    let y := m.write W .self ❯ f
    y ∈ (W.deck z).deg hi ∧ y ∈ (W.deck z).van 0 (lo+d) ∧
    y - f ∈ W.powerOrder z 1 (w+d) := by
  have hx' := m.below hx hd
  refine ⟨mem_of_le ((W.deck z).deg_mono hr) (m.cost fast _ hf hx),
    mem_of_le ((W.deck z).van_anti _ hl) ?_,
    mem_of_le (W.order_anti _ _ hw) ?_⟩
  · simpa using m.mark_zero (Stroke.self_read 0) hx'
  · simpa using mem_of_le (W.roots_one z 1 D.gain_pos.le)
      (m.mark_one (Stroke.self_read 1) hx')


lemma write_desk (u g) : (W.desk u).Central (m.write W g) :=
  m.write_central W (by simp) (by simp) g

private lemma margin (hl : lo < D.gain) (hr : D.cost < hi) (hw : w < D.gain - W.D) :
    ∃ d, 0 < d ∧ d ≤ D.s ∧ lo + d ≤ D.gain ∧ d + D.cost ≤ hi ∧
    w + d ≤ D.gain - W.D ∧ d ≤ hi := by
  refine ⟨min (min (D.gain-lo) (hi-D.cost)) (min (D.gain-W.D-w) D.s), ?_⟩
  have := D.pos
  have := D.cost_pos
  grind

include m in
lemma step_one (fast : D.Fast W V) (stable : (W.deck z).Stable V)
    (hl : lo < D.gain) (hr : D.cost < hi) (hw : w < D.gain - W.D) :
    W.Step V ⊥ 1 1 lo hi w := by
  obtain ⟨_,hd,hs,hl,hr,hw,hd'⟩ := margin hl hr hw
  refine W.step_via z W.safe_bot _ (fun u => m.write_desk u .self) stable hd hd'
    (fun _ _ _ => Commute.one_left _) (fun _ _ => Commute.one_left _) ?_
  intro f hf hx
  obtain ⟨h₁,h₂,h₃⟩ := m.writer fast hs hl hr hw hf hx
  simp only [sup_bot_eq]
  exact ⟨h₁,h₂,h₃,by rwa [one_act]⟩


end Dial.Medium

lemma Dial.Tuned.step {D : Dial p} {W : Window p C} {V}
    (h : D.Tuned W V) {lo hi w}
    (hl : lo < D.gain) (hr : D.cost < hi) (hw : w < D.gain - W.D)
    (b) : W.Step V ⊥ (TiltInt.sharp b) (D.note W b) lo hi w := by
  obtain ⟨_,hd,hs,hl,hr,hw,hd'⟩ := Medium.margin hl hr hw
  obtain ⟨z,m⟩ := D.medium.exists
  refine W.step_via z W.safe_bot _ (fun u => m.write_desk u .self) (h.stable z) hd hd'
    (fun _ => D.note_central W (by simp) b) (m.note W b) ?_
  intro f hf hx
  obtain ⟨h₁,h₂,h₃⟩ := m.writer h.fast hs hl hr hw hf hx
  simp only [sup_bot_eq]
  exact ⟨h₁,h₂,h₃,mem_of_le (W.order_anti _ _ hw)
    (mem_of_le (W.roots_one z b D.gain_pos.le) (h.write_van m b hf (m.below hx hs)))⟩

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
