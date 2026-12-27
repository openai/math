module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Bi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Interlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Rounding


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Common.Hodge Filter Topology

variable {p : Nat.Primes} {h k l : EdgeProfile p} {A B : Chart p}

lemma Strict.eventually_scale (e : Strict h k) :
    ∀ᶠ t in 𝓝 1, Strict h (k.scale t) := by
  obtain ⟨u,hu,e⟩ := e.enlarge
  have hp := zero_lt_one.trans hu
  filter_upwards [lt_mem_nhds (inv_lt_one_of_one_lt₀ hu)] with t ht x hx
  have ex := e x (by rwa [h.support_scale hp])
  rw [h.scale_apply hp.le] at ex
  rw [k.scale_apply ((inv_pos.mpr hp).trans ht).le]
  exact ((lt_inv_mul_iff₀ hp).mpr ex).trans_le (by gcongr; exact k.nonneg _)

lemma ev_strict (h : EdgeProfile p) :
    ∀ᶠ t in 𝓝[<] 1, Strict (h.scale t) h := by
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  simpa using Strict.of_scale (h := h) ht.1 ht.2

lemma Strict.between (e : Strict h k) : ∃ l, Strict h l ∧ Strict l k := by
  obtain ⟨t,ht,u⟩ := (((eventually_nhdsWithin_of_eventually_nhds e.eventually_scale)).and
    (ev_strict k)).exists
  exact ⟨_,ht,u⟩

abbrev Chart.P (A : Chart p) := A.product (amb p)

variable {I J : Ideal (Bi p)} {a b : ℕ}

def Cuts (I : Ideal (Bi p)) (a b : ℕ) : Prop :=
  (p:Bi p)^a ∈ I ∧ (amb p).X^b ∈ I

namespace Cuts
lemma mono (h : Cuts I a b) (e : I ≤ J) : Cuts J a b := ⟨e h.1,e h.2⟩

lemma bigger (h : Cuts I a b) {a' b'} (i : a ≤ a') (j : b ≤ b') : Cuts I a' b' :=
  ⟨I.mem_of_dvd (pow_dvd_pow _ i) h.1, I.mem_of_dvd (pow_dvd_pow _ j) h.2⟩

lemma zeroP (h : Cuts I a b) : (p:Bi p ⧸ I)^a = 0 := by
  simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h.1

lemma zeroX (h : Cuts I a b) : (Ideal.Quotient.mk I (amb p).X)^b = 0 := by
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact h.2

end Cuts

lemma sandwich (hh : A.Stable h) (hk : B.Stable k) (e : Strict h k) (a b : ℕ) :
    ∀ᶠ z in A.sampling h ×ˢ B.sampling k, ∀ I, Cuts I a b →
      ∀ i, A.P i z.1 ∈ I → ∀ j, B.P j z.2 ∈ I := by
  filter_upwards [Chart.interlace.{0} hh hk e a b] with z g I c i hi j
  have d := g _ ((amb p).map (Ideal.Quotient.mk I)) c.zeroP c.zeroX i j
  rwa [← Chart.map_product,← Chart.map_product,Ideal.Quotient.eq_zero_iff_mem.mpr hi,
    zero_dvd_iff,Ideal.Quotient.eq_zero_iff_mem] at d

def Falls (I : Ideal (Bi p)) (h : EdgeProfile p) : Prop :=
  ∀ A : Chart p, A.Stable h → ∀ᶠ s in A.sampling h, ∀ i, A.P i s ∈ I

namespace Falls

lemma mono (hf : Falls I h) (e : I ≤ J) : Falls J h :=
  fun A hh => (hf A hh).mono fun _ hs i => e (hs i)

lemma of_frequent (c : Cuts I a b) (e : Strict h k) (hh : A.Stable h)
    (hf : ∃ᶠ s in A.sampling h, ∃ i, A.P i s ∈ I) : Falls I k := by
  intro B hk
  obtain ⟨P,hP,Q,hQ,g⟩ := eventually_prod_iff.mp (sandwich hh hk e a b)
  obtain ⟨s,⟨i,hi⟩,hs⟩ := (hf.and_eventually hP).exists
  exact hQ.mono fun _ ht => g hs ht I c i hi

lemma strict (hf : Falls I h) (c : Cuts I a b) (e : Strict h k) : Falls I k := by
  obtain ⟨A,hA⟩ := (Chart.stable_profile h).exists
  exact of_frequent c e hA ((hf A hA).mono (fun _ hs => ⟨_,hs false⟩)).frequently

lemma inf (hf : Falls I h) (hg : Falls J h) : Falls (I ⊓ J) h :=
  fun A hh => ((hf A hh).and (hg A hh)).mono fun _ p i => ⟨p.1 i,p.2 i⟩

end Falls

/-- Open ideal of the lower ring topology. -/
structure Open (h : EdgeProfile p) (I : Ideal (Bi p)) : Prop where
  cuts : ∃ a b, Cuts I a b
  falls : ∃ k, Strict k h ∧ Falls I k

namespace Open

lemma mono (hi : Open h I) (e : I ≤ J) : Open h J :=
  let ⟨a,b,c⟩ := hi.cuts
  let ⟨k,hk,f⟩ := hi.falls
  ⟨⟨a,b,c.mono e⟩,k,hk,f.mono e⟩

lemma profile (hi : Open h I) (e : h ≤ k) : Open k I :=
  let ⟨u,hu,f⟩ := hi.falls
  ⟨hi.cuts,u,hu.right e,f⟩

lemma cuts_eventually (hi : Open h I) : ∀ᶠ n in atTop, Cuts I n n := by
  obtain ⟨a,b,c⟩ := hi.cuts
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b] with n e f
  exact c.bigger e f

lemma falls_self (hi : Open h I) : Falls I h :=
  let ⟨_,_,c⟩ := hi.cuts
  let ⟨_,e,f⟩ := hi.falls
  f.strict c e

lemma falls_eventually (hi : Open h I) : ∀ᶠ t in 𝓝[<] 1, Falls I (h.scale t) := by
  obtain ⟨a,b,c⟩ := hi.cuts
  obtain ⟨k,e,f⟩ := hi.falls
  exact eventually_nhdsWithin_of_eventually_nhds (e.eventually_scale.mono fun _ => f.strict c)

lemma inf (hi : Open h I) (hj : Open h J) : Open h (I ⊓ J) := by
  obtain ⟨n,c,d⟩ := (hi.cuts_eventually.and hj.cuts_eventually).exists
  obtain ⟨t,e,f,g⟩ := ((ev_strict h).and (hi.falls_eventually.and hj.falls_eventually)).exists
  exact ⟨⟨n,n,⟨c.1,d.1⟩,c.2,d.2⟩,_,e,f.inf g⟩

lemma top (h : EdgeProfile p) : Open h ⊤ :=
  let ⟨_,e⟩ := (ev_strict h).exists
  ⟨⟨0,0,trivial,trivial⟩, _,e,fun _ _ => .of_forall fun _ _ => trivial⟩

lemma of_frequent (c : Cuts I a b) (e : Strict k h) (hk : A.Stable k)
    (hf : ∃ᶠ s in A.sampling k, ∃ i, A.P i s ∈ I) : Open h I :=
  let ⟨_,f,g⟩ := e.between
  ⟨⟨_,_,c⟩,_,g,Falls.of_frequent c f hk hf⟩

lemma zero (hi : Open 0 I) : 1 ∈ I := by
  obtain ⟨A,ha⟩ := (Chart.stable_profile (0 : EdgeProfile p)).exists
  obtain ⟨s,ho,f⟩ := ((A.eventually_on _).and (hi.falls_self A ha)).exists
  have hs : s.labels = 0 := by
    by_contra ne
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero ne
    simpa using ho x hx
  simpa [Chart.P,Chart.product,hs] using f false

end Open

def basis (h : EdgeProfile p) : Basis (Bi p) :=
  ⟨Open h, Open.mono, Open.top h, Open.inf⟩

lemma Basis.Stage.openIdeal (i : (basis h).Stage) : Open h i.ideal := i.mem

def box (a b : ℕ) (w : Bi p) : Ideal (Bi p) := Ideal.span {w,(p:Bi p)^a,(amb p).X^b}

lemma box_le {w : Bi p} : box a b w ≤ I ↔ w ∈ I ∧ Cuts I a b := by
  simp [box,Ideal.span_le,Set.insert_subset_iff,Cuts]

lemma box_cuts (a b) (w : Bi p) : Cuts (box a b w) a b :=
  (box_le.mp le_rfl).2

lemma box_mem (a b) (w : Bi p) : w ∈ box a b w := (box_le.mp le_rfl).1

lemma box_open (e : Strict k h) (hk : A.Stable k) (a b : ℕ) :
    ∀ᶠ s in A.sampling k, ∀ i, Open h (box a b (A.P i s)) := by
  obtain ⟨l,f,g⟩ := e.between
  obtain ⟨B,hl⟩ := (Chart.stable_profile l).exists
  filter_upwards [(sandwich hk hl f a b).curry] with s hs i
  refine Open.of_frequent (box_cuts ..) g hl ((hs.mono (fun t ht => ?_)).frequently)
  exact ⟨false,ht _ (box_cuts ..) i (box_mem _ _ _) _⟩

lemma min_stage (e : Strict k h) (a b : ℕ) :
    ∃ j : (basis h).Stage, ∀ I, Cuts I a b → Falls I k → j.ideal ≤ I := by
  obtain ⟨l,f,g⟩ := e.between
  obtain ⟨A,hk⟩ := (Chart.stable_profile k).exists
  obtain ⟨B,hl⟩ := (Chart.stable_profile l).exists
  obtain ⟨P,hP,Q,hQ,H⟩ := eventually_prod_iff.mp (sandwich hk hl f a b)
  obtain ⟨t,ht,ho⟩ := (hQ.and (box_open g hl a b)).exists
  refine ⟨⟨_,ho false⟩,fun I c h => ?_⟩
  obtain ⟨s,hs,hi⟩ := (hP.and (h A hk)).exists
  exact box_le.mpr ⟨H hs ht I c false (hi _) _,c⟩

lemma stage_seq (h : EdgeProfile p) :
    ∃ s : ℕ → (basis h).Stage, Tendsto s atTop atBot := by
  obtain ⟨u,-,-,hu⟩ := exists_seq_strictMono_tendsto_nhdsWithin (1:ℝ)
  have he (n) : ∃ j : (basis h).Stage, Strict (h.scale (u n)) h →
      ∀ I, Cuts I n n → Falls I (h.scale (u n)) → j.ideal ≤ I := by
    by_cases e : Strict (h.scale (u n)) h
    · obtain ⟨j,hj⟩ := min_stage e n n
      exact ⟨_,fun _ => hj⟩
    · exact ⟨default,fun m => (e m).elim⟩
  choose s hs using he
  refine ⟨s,tendsto_atBot.mpr fun i => ?_⟩
  filter_upwards [hu.eventually (ev_strict h), i.openIdeal.cuts_eventually,
    hu.eventually i.openIdeal.falls_eventually] with n e c f
  exact hs n e _ c f

def turn (g : WeilGroup p) := ((amb p).turn g⁻¹).eval

lemma turn_x (g : WeilGroup p) (a) : turn g ((amb p).x a) = (amb p).x a :=
  Axes.eval_x _ _

lemma turn_X (g : WeilGroup p) : turn g (amb p).X = (amb p).X := turn_x _ _

lemma turn_y (g : WeilGroup p) (a) :
    turn g ((amb p).y a) = (amb p).y (g.hat.symm a) := by
  simp [turn,Axes.turn]

lemma turn_P (g : WeilGroup p) (A : Chart p) (sh s) :
    turn g (A.P sh s) = (A.translate g⁻¹).P sh (s.align g) := by
  rw [turn,Chart.P,Axes.eval_product,← Chart.translate_product]

lemma turn_cont (h : EdgeProfile p) (g : WeilGroup p) :
    Basis.Continuous (basis h) (basis (h.align g)) (turn g) := by
  rintro I (hi : Open _ I)
  obtain ⟨a,b,c⟩ := hi.cuts
  obtain ⟨t,e,f⟩ := ((ev_strict h).and hi.falls_eventually).exists
  refine ⟨⟨a,b,?_,?_⟩,_,e,fun A hk => ?_⟩
  · rw [Ideal.mem_comap,map_pow,map_natCast]; exact c.1
  · rw [Ideal.mem_comap,map_pow,turn_X]; exact c.2
  · have he : (h.align g).scale t = (h.scale t).align g := EdgeProfile.ext fun _ => rfl
    rw [he] at f
    filter_upwards [(tendsto_align g).eventually (f _ (stable_align hk g))] with s hs i
    rw [Ideal.mem_comap,turn_P]
    exact hs i

lemma res_cont (e : k ≤ h) : Basis.Continuous (basis h) (basis k) (RingHom.id _) := by
  rintro I (hi : Open k I)
  rw [Ideal.comap_id]
  exact hi.profile e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
