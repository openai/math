module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Score

/-! # Depth estimates

For short bands with matching jets the window includes a pair of
trench (depth) estimates. These lift through amplification, as they
can be expressed by inclusions using binary meets, kernels, images
(and preimages).
On a small event and sample beat, apply them to the pair scalar
and shift on a short initial band; they match in sufficient width.
Taking arbitrarily small margins, this implies precise depth shift
and rebound rules globally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Topology Phase

namespace Ampl.Package

open CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    (P : Package C) {X Y : C}

def sub (S : Subobject X) := P.cut (fun _ => S)

lemma sub_mono : Monotone (P.sub (X := X)) :=
  fun _ _ h => P.cut_le (Eventually.of_forall fun _ => h)

lemma sub_size (S : Subobject X) : size (P.sub S) = size S :=
  P.size_eq _ tendsto_const_nhds

lemma sub_inf (S T : Subobject X) : P.sub (S ⊓ T) = P.sub S ⊓ P.sub T :=
  P.cut_inf _ _

lemma sub_top : P.sub (X := X) ⊤ = ⊤ := P.cut_top _

lemma sub_bot : P.sub (X := X) ⊥ = ⊥ := P.cut_bot _

lemma sub_push (S : Subobject X) (a : End X) :
    P.sub (S.push a.coeHom) = (P.sub S).push (P.const X a).coeHom :=
  P.cut_push _ _

lemma sub_dead (a : End X) : P.sub (dead a) = dead (P.const X a) :=
  P.cut_kernel _

lemma sub_pull (S : Subobject X) (a : End X) :
    P.sub (S.pull a.coeHom) = (P.sub S).pull (P.const X a).coeHom := by
  have ker {Y} (f : X ⟶ Y) :
      P.sub (kernelSubobject f) = kernelSubobject (P.hom (fun _ => f)) := P.cut_kernel _
  rw [← Subobject.kernel_proj S, ← Subobject.kernel_comp, ker, ker,
    P.hom_comp, Subobject.kernel_comp]
  rfl

lemma sub_reach (a : End X) : P.sub (reach a) = reach (P.const X a) :=
  P.cut_image _


lemma sub_le {S T : Subobject X} : P.sub S ≤ P.sub T ↔ S ≤ T := by
  refine ⟨fun h => inf_eq_left.mp (eq_of_le_of_size_eq inf_le_left ?_),fun h => P.sub_mono h⟩
  rw [← P.sub_size (S ⊓ T), P.sub_inf,inf_of_le_left h,P.sub_size]

end Ampl.Package

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

namespace Window
variable (W : Window p C)

def trench (d) := amp.sub (W.tail d)

lemma trench_anti : Antitone W.trench :=
  fun _ _ h => amp.sub_mono (W.tail_anti h)

lemma trench_zero : W.trench 0 = ⊤ := by rw [trench,W.tail_zero,amp.sub_top]
lemma trench_D : W.trench W.D = ⊥ := by rw [trench,W.tail_D,amp.sub_bot]

lemma trench_cont : Continuous W.trench :=
  Console.Sized.continuous_chain
    (fun a b => (le_total b a).imp (W.trench_anti ·) (W.trench_anti ·))
    (by simp only [trench,amp.sub_size,W.size_tail];fun_prop)

lemma trench_stable (u d) : (W.desk u).Stable (W.trench d) := by
  refine Console.stable_of _ fun c I => ?_
  rw [desk,W.pad_rewrite]
  exact sends_push.mpr (amp.cut_push_le (Eventually.of_forall fun _ => W.repl_tail ..))

lemma trench_late {a} (ha : a ∈ W.late) (d) : Pres a (W.trench d) :=
  W.late_le (stabilizer_closed (W.trench d))
    (Eventually.of_forall fun _ => W.trench_stable ..) ha


lemma desk_band_eq (u I) : (W.desk u).band I = amp.sub ((W.key u).band I) := by
  rw [desk,Console.band,Console.band,W.pad_P_orig,amp.sub_reach]

lemma desk_tay (u a d) :
    (W.desk u).tay (fixedCenter a).val d = amp.const W.V ((W.key u).tay a.val d) :=
  W.pad_rewrite_orig ..

lemma trench_pass (b : Beat) {u : Ori} (hu : b.dst ≤ u.span)
    {a : CpInt p} {v R t : ℝ} (hR : max W.D v < R) (hv : 0 ≤ v) (ha : valp p a.val = ↑v) (ht : t ≤ W.D) :
    let k := W.desk u
    let z := k.tay (fixedCenter a).val 1
    k.deg b.d ⊓ ((k.band b.dst ⊓ W.trench t).push z.coeHom)
        ≤ W.trench (min W.D (t + v*b.dst.fst) - R*b.d) ∧
    k.band b.dst ⊓ ((k.deg b.d ⊓ W.trench t).pull z.coeHom)
        ≤ W.trench (t - v*b.dst.fst - R*b.dst.length) := by
  simp only [Console.deg,desk_band_eq,desk_tay,trench,← amp.sub_inf,
    ← amp.sub_push,← amp.sub_pull,amp.sub_le]
  have len : (u.head b.d).length = b.d := b.length (u := u) hu
  have h := W.depth_match u (u.head b.d) b.dst a.val v R
    (u.head_le _) rfl hu hv ha hR ((len.le.trans b.width).trans b.short) b.short
  rw [len] at h
  let k := W.key u
  have matchJet (y : El W.V) :
      k.tay a.val 1 ❯ y - y ∈ W.jet u a.val 1 := by
    simpa using! Subobject.neg_mem _ (k.sub_tay a.val 1 y)
  constructor

  · refine FM.le_iff.mpr fun {x} hx => ?_
    obtain ⟨hi,hx⟩ := FM.mem_inf.mp hx
    obtain ⟨y,hy,rfl⟩ := (mem_push ..).mp hx
    obtain ⟨hb,hy⟩ := FM.mem_inf.mp hy
    exact (h _ y hi hb (matchJet y) t ht).1 hy
  · refine FM.le_iff.mpr fun {y} hy => ?_
    obtain ⟨hb,hy⟩ := FM.mem_inf.mp hy
    obtain ⟨hi,hx⟩ := FM.mem_inf.mp ((mem_pull ..).mp hy)
    exact (h _ y hi hb (matchJet y) t ht).2 hx

end Window

omit [Length C] [Length.Complete C] in
lemma Sends.pres_pull {Y : C} {e f : End Y} (h : Commute e f)
    {V : Subobject Y} (hv : Pres f V) : Pres f (V.pull e.coeHom) := by
  intro x hx
  refine (mem_pull ..).mpr ?_
  change e ❯ f ❯ x ∈ V
  rw [h.acts]
  exact hv ((mem_pull ..).mp hx)

namespace Beat.Works
variable {A : Air p C} {j : ℕ} {u : Ori} {b : Beat} {B}
    (h : b.Works A.actor (A.w.fixed u) j B)
    {a : TiltInt p} {v R : ℝ} (hR : max A.w.D v < R)
    (hv : 0 ≤ v)
    (ha : valp p (TiltInt.sharp a).val = ↑v)

include h hR hv ha

lemma forward {t} (ht : t ≤ A.w.D) :
    Sends (A.tune (phi j a)) (reach (A.time B) ⊓ A.w.trench t)
      (A.w.trench (min A.w.D (t + v*b.dst.fst) - R*b.d)) := by
  have hm := h.fits
  have c := A.tune_desk (phi j a) u
  let k := A.w.desk u
  refine Console.test_sends (((A.time_neutral B).desk u).reach.inf (A.w.trench_stable ..))
    (A.w.trench_stable ..) b.pos c ?_
  intro f hf hd
  obtain ⟨hf,hft⟩ := FM.mem_inf.mp hf

  have e := h.precision hf hd a
  exact mem_of_le (A.w.trench_pass b hm hR hv ha ht).1 (FM.mem_inf.mpr
    ⟨c.deg hd,(mem_push ..).mpr ⟨_,FM.mem_inf.mpr
      ⟨k.apply_shift hm f,(A.w.trench_stable u t).shift _ hft⟩,e⟩⟩)

lemma inverse {t} (ht : t ≤ A.w.D) :
    reach (A.time B) ⊓ (A.w.trench t).pull (A.tune (phi j a)).coeHom ≤
      A.w.trench (t - v*b.dst.fst - R*b.dst.length) := by
  have hm := h.fits
  let k := A.w.desk u
  have c := A.tune_desk (phi j a) u
  refine Console.test_le (((A.time_neutral B).desk u).reach.inf (fun _ hg ↦
      Sends.pres_pull (c _ hg) ((A.w.trench_stable u t).mem hg)))
    (A.w.trench_stable ..) b.pos (FM.le_iff.mpr fun {f} hf => ?_)
  obtain ⟨hf,hd⟩ := FM.mem_inf.mp hf
  obtain ⟨hf,hz⟩ := FM.mem_inf.mp hf
  rw [← k.shift_back (u.head_le _) hm ((b.length hm).le.trans b.width) hd]
  refine (A.w.trench_stable u _).shift _ (mem_of_le (A.w.trench_pass b hm hR hv ha ht).2
    (FM.mem_inf.mpr ⟨k.apply_shift hm f,(mem_pull ..).mpr ?_⟩))
  erw [h.precision hf hd a]
  exact FM.mem_inf.mpr ⟨c.deg hd,(mem_pull ..).mp hz⟩

end Beat.Works


namespace Air
variable (A : Air p C)

lemma trench_near {a v} (ha : Mark a v) (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ B, MeasurableSet B → B ⊆ U →
    (∀ t ≤ A.w.D,
      Sends (A.tune a) (reach (A.time B) ⊓ A.w.trench t)
        (A.w.trench (min A.w.D (t + v/Real.exp x) - ε))) ∧
    ∀ t ≤ A.w.D, reach (A.time B) ⊓ (A.w.trench t).pull (A.tune a).coeHom ≤
      A.w.trench (t - v/Real.exp x - ε) := by
  obtain ⟨j,hj,-⟩ := Beat.big p x A.w.D 0
  let q := wave p j x
  let m := v / p^j
  have hm := ha.root j
  have hm0 : 0 ≤ m := hm.nonneg
  have eq : m * q = v / Real.exp x := by
    unfold q m; rw [wave,zpow_natCast,Real.exp_neg]
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos (prime_pos p) j).ne'];rfl
  obtain ⟨R,hR⟩ := exists_gt (max A.w.D m)
  have hr0 : 0 < R := lt_of_le_of_lt (hm0.trans (le_max_right ..)) hR
  let e := ε/(m+2*R)
  have e0 : 0 < e := div_pos he (by positivity)
  have cost : (m+2*R)*e = ε := mul_div_cancel₀ _ (by positivity)

  obtain ⟨b,hb,hl',hr⟩ := Beat.tune (wave_pos ..) (sub_lt_self q e0)
    (lt_add_of_pos_right q e0)
  obtain ⟨u,hu⟩ := (eventually_wide b.dst.snd).exists
  obtain ⟨U,hU,h⟩ := hb.near A.hp (A.resonates u) hj (b.fits hu)
  refine ⟨U,hU,fun B mb hs => ?_⟩
  have hw := h B mb hs
  have ez : phi (j : ℤ) (phi (-(j : ℤ)) a) = a := by
    rw [← phi_add,add_neg_cancel,phi,zpow_zero];rfl
  have hr' := b.dst.fst_le_snd.trans hr
  have err : R*b.dst.length ≤ R*(2*e) := by
    apply mul_le_mul_of_nonneg_left _ hr0.le
    rw [NonemptyInterval.length]; linarith
  rw [←ez]
  constructor
  · intro t ht
    refine (hw.forward hR hm0 hm.sharp ht).mono le_rfl (A.w.trench_anti ?_)
    have := (mul_le_mul_of_nonneg_left b.width hr0.le).trans err
    rw [le_sub_iff_add_le, le_min_iff]
    constructor
    · linarith [min_le_left A.w.D (t + v/Real.exp x),mul_nonneg hm0 e0.le]
    · linarith [min_le_right A.w.D (t + v/Real.exp x),mul_le_mul_of_nonneg_left hl' hm0]
  · intro t ht
    exact (hw.inverse hR hm0 hm.sharp ht).trans (A.w.trench_anti (by
      linarith [mul_le_mul_of_nonneg_left hr' hm0]))

end Air

lemma Window.trench_close (W : Window p C) {V : Subobject W.room} {d}
    (h : ∀ ε : ℝ, 0 < ε → V ≤ W.trench (d-ε)) :
    V ≤ W.trench d := by
  have hc : Continuous fun e => W.trench (d-e) := W.trench_cont.comp (by fun_prop)
  have h0 : V ≤ W.trench (d-0) := le_of_tendsto_of_tendsto tendsto_const_nhds
    (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_mem_nhdsWithin.mono fun e he => h e he)
  rwa [sub_zero] at h0


namespace Air
variable (A : Air p C)

/-- Forward depth at low coefficients. -/
theorem depth (a : TiltInt p) (B : Set ℝ) {d}
    (hd : ∀ x ∈ B, ↑(d * Real.exp x) ≤ Tilt.v a.val) (t : ℝ) :
    Sends (A.tune a) (reach (A.time B) ⊓ A.w.trench t) (A.w.trench (t+d)) := by
  by_cases haz : a = 0
  · intro; simp [haz]
  obtain ⟨v,hv⟩ := mark_exists haz
  have hx (x) (hx : x ∈ closure (B ∩ strip p)) : d ≤ v / Real.exp x :=
    (le_div_iff₀ (Real.exp_pos _)).mpr
      (closure_minimal (t := {x | d * Real.exp x ≤ v})
        (fun x hx => WithTop.coe_le_coe.mp ((hd x hx.1).trans hv.val.le))
        (isClosed_le (by fun_prop) continuous_const) hx)
  rcases le_total A.w.D t with ht|ht
  · intro f hf
    have h := mem_of_le (A.w.trench_anti ht) (FM.mem_inf.mp hf).2
    rw [A.w.trench_D,FM.mem_bot] at h
    simp [h]
  have cut : A.w.trench (min A.w.D (t+d)) ≤ A.w.trench (t+d) := by
    rcases le_total A.w.D (t+d) with h | h
    · rw [min_eq_left h,A.w.trench_D]
      exact bot_le
    · rw [min_eq_right h]
  refine Sends.mono ?_ le_rfl cut
  refine sends_push.mpr (A.w.trench_close fun ε he => sends_push.mp ?_)
  intro f hf
  obtain ⟨hf,htf⟩ := FM.mem_inf.mp hf
  let T := A.w.trench (min A.w.D (t+d)-ε)
  refine patch_on (p := p) A.time_range hf (fun y => A.tune a ❯ y ∈ T)
    (by simp) (fun _ _ hu hv => by rw [map_add]; exact T.add_mem hu hv) ?_

  intro x hxb
  obtain ⟨U,hU,h⟩ := A.trench_near hv x he
  exact ⟨U,hU,fun V mv hs _ => mem_of_le
    (A.w.trench_anti (sub_le_sub (min_le_min le_rfl (add_le_add le_rfl (hx x hxb))) le_rfl))
    ((h V mv hs).1 t ht (FM.mem_inf.mpr
      ⟨act_mem_reach ..,A.w.trench_late (A.time_late V) _ htf⟩))⟩

/-- Reverse depth at low coefficients. -/
theorem return_depth (a : TiltInt p) (B : Set ℝ) {d t} (ht : t ≤ A.w.D)
    (hd : ∀ x ∈ B, Tilt.v a.val ≤ ↑((t-d) * Real.exp x)) :
    reach (A.time B) ⊓ (A.w.trench t).pull (A.tune a).coeHom ≤ A.w.trench d := by
  refine A.w.trench_close fun ε he => FM.le_iff.mpr fun {f} hf => ?_
  obtain ⟨hf,hz⟩ := FM.mem_inf.mp hf
  let T := A.w.trench (d-ε)
  refine patch_on (p := p) A.time_range hf (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) ?_
  intro x hx
  obtain ⟨y,hy⟩ := closure_nonempty_iff.mp ⟨x,hx⟩
  have ha := ((hd y hy.1).trans_lt (WithTop.coe_lt_top _)).ne
  obtain ⟨v,hv⟩ : ∃ v, Mark a v := ⟨_,(WithTop.coe_untop _ ha).symm⟩
  have hl : v / Real.exp x ≤ t-d :=
    (div_le_iff₀ (Real.exp_pos _)).mpr
      (closure_minimal (t := {x | v ≤ (t-d)*Real.exp x})
        (fun x hx => WithTop.coe_le_coe.mp (hv.val.ge.trans (hd x hx.1)))
        (isClosed_le continuous_const (by fun_prop)) hx)
  obtain ⟨U,hU,h⟩ := A.trench_near hv x he
  exact ⟨U,hU,fun V mv hs _ => mem_of_le
    (((h V mv hs).2 t ht).trans (A.w.trench_anti (by linarith)))
    (FM.mem_inf.mpr ⟨act_mem_reach ..,
      Sends.pres_pull (A.tune_time _ _) (A.w.trench_late (A.time_late V) _) hz⟩)⟩

end Air
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
