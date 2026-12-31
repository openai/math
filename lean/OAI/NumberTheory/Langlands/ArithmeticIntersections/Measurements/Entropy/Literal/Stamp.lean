module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Floor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Marker
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Marker caps

Any prime valuations; die noise localized at 2 regardless of prime.
Bit reveal exhausts noise energy; raw bit bound from initial wings.
Thus tight energy regardless of aperture. Then apply the marker comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter NumberField MeasureTheory
open Real (log exp)
open scoped Topology RealInnerProductSpace Classical

set_option autoImplicit false

namespace Literal.Mark

open Mint (bit noise)

variable {I : Type} (m : Mark I)

lemma Zpos (i : I) : 0 < m.Z i :=
  mul_pos (by exact_mod_cast m.pos i) (Real.log_pos (by exact_mod_cast m.p.prop.one_lt))

lemma breadth (i : I) : (m.octave i).breadth = 1/(2*m.a i) := by
  unfold Band.breadth; dsimp [octave]; ring

def kite (P : Palette) (o : Pole) : Kite I (Word I) :=
  ⟨o,m.octave,m.root,P,m.symbol⟩

variable (P : Palette) (o : Pole)

lemma text (i : I) (j : Word I) :
    (m.kite P o).text i j = m.p.val ^ m.n i * j.1.toNat + (j.2 i).toNat := by
  let f := (P.F.emb.comp P.color.toAlgHom.toRingHom).comp
    (algebraMap (𝓞 P.F) P.F)
  change f (m.symbol i j) = _
  simp [symbol]


variable [Fintype I]

lemma gain (C) : (m.kite P o).gain C = C.arch * log 2 := by
  have t (i) : ((m.kite P o).band i).toll = log 2 := by
    simp [kite,Band.toll,octave,mul_div_cancel_right₀ _ (m.ha i).ne']
  simp [Kite.gain,Kite.loss,t,Word,Nat.card_eq_fintype_card,
    Real.log_mul,Real.log_pow]
  ring
def rise (G : ℝ) (i : I) := if i = m.root then 0 else G

def fee (G s : ℝ) :=
  ∑ i, ((if i = m.root then s * m.Z m.root / (2*m.a m.root) else 0)
    + s * (1/m.a i * (100 * exp (-G)))
    + s * (m.rise G i * (m.octave i).breadth))

private lemma head_order :
    ∀ᶠ t in atTop, ∀ w, ∀ i, i ≠ m.root →
      ((m.kite P o).receiver w t 0).h i + m.Z m.root < ((m.kite P o).receiver w t 0).h m.root := by
  have sep : ∀ᶠ t in atTop, ∀ i, i ≠ m.root → m.Z m.root < t * (m.a i - m.a m.root) := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_gt_atTop (m.Z m.root / (m.a i - m.a m.root))]
      with t ht hi
    exact (div_lt_iff₀ (sub_pos.mpr (m.lt hi))).mp ht
  filter_upwards [sep, eventually_ge_atTop 0] with t h ht w i hi
  simp only [Kite.receiver,kite,octave,posPart_eq_self.mpr ht,Pi.zero_apply]
  linarith [h i hi]


variable [VerticalSystem] [SaveAPI] {V : Venue}

lemma launches {G} (h : m.Gap G) :
    (m.kite P o).LaunchFee V (m.rise G) (m.fee G) := by
  classical
  refine ⟨?_,?_⟩
  · unfold fee
    apply continuous_finsetSum; intro i _
    by_cases hi : i = m.root <;> simp only [hi,↓reduceIte] <;> fun_prop
  filter_upwards [eventually_ge_atTop ({m.p} : Finset Nat.Primes)] with E hE
  filter_upwards [eventually_gt_atTop 0,m.head_order P o] with t ht hh w F hw sh
  let r := (m.kite P o).receiver w t 0
  have hr : r.Valid := (m.kite P o).valid hw ht le_rfl
  simp_rw [← Kite.sensor_rig,PF.Samples.pull_id]
  have shift (d : ℝ) : d • m.rise G = fun i => if i = r.root then 0 else d * G := by
    funext i
    simp [rise,show r.root = m.root from rfl]
  simp_rw [shift]
  refine (V.M.compare_marker_prime V.ap m.p m.n Prod.fst (fun i (j : Word I) => j.2 i) (m.text P o) hr
    (by simp [r,Kite.receiver]) (hE (Finset.mem_singleton_self _)) (zero_le_one.trans h.one_le)
    (hh w) h.big h.fine).cost ?_
  rw [finsum_eq_sum_of_fintype]
  apply Finset.sum_le_sum
  intro i _
  have hap : r.aperture i ≤ F.arch * (1/m.a i) := (m.kite P o).aperture hw ht sh i
  have hex : r.exposure i ≤ F.arch * (1/(2*m.a i)) := by
    rw [← m.breadth]; exact (m.kite P o).exposure hw ht sh i
  rw [show r.root = m.root from rfl]
  rw [m.breadth,rise]
  rw [← show m.Z m.root = m.n m.root * log m.p.val from rfl]
  have hz := m.Zpos m.root
  have hg := (zero_le_one.trans h.one_le)
  split
  · subst i
    exact (add_le_add (mul_le_mul_of_nonneg_right hex (by positivity))
      (mul_le_mul_of_nonneg_right hap (by positivity))).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right hap (by positivity)).trans_eq (by ring)


private lemma quiet {w : View V} (h : w.p.val = 2)
    {s : Raster V (Word I)}
    (home : w.Home s (sparkCode _))
    (sil : w.Silent s o (info Prod.fst))
    (tags : ∀ i, w.Tag s P o (m.a i) (2*m.a i) 1 (m.symbol i)) :
    w.Quiet s o (sparkCode _) := by
  have n (i) : w.Quiet s o (info (noise i)) := by
    let f : Bool → 𝓞 P.F := fun b => m.p.val ^ m.n i * b.toNat
    refine View.Roll.quiet (a := m.a i) (d := 1) ?_ (m.ha i) zero_lt_one
      (by simpa [h] using Mint.noise_range i)
    have t := tags i
    rw [← show (w.p.val : ℝ) = 2 by exact_mod_cast h] at t
    apply (t.sub (sil.mono (info_map_le _ f)).tag).roll (home.comp (noise i)) 1
    intro x
    simp [noise,symbol,f]
  exact ((sil.mono (info_map_le Prod.fst (fun b : Bool => (b.toNat : ℤ)))).quiet.sup
    (View.Quiet.iSup n)).mono (Mint.coin_code id)

private lemma bit_split (d : Clock) {A : Stack V (Word I)} {e c}
    (u : Ready A {⟨⟨d,o⟩,sparkCode _,e⟩})
    (k : Budget A c)
    (tags : ∀ i (w : View V), w.Tag (focus A d) P o (m.a i) (2*m.a i) 1 (m.symbol i)) :
    e = energy A ⟨d,o⟩ (info Prod.fst) := by
  have le := info_map_le (@id (Word I)) Prod.fst
  have p := u.pin.mono le

  obtain ⟨n,v,f⟩ := ((u.disclose le).and (u.sound.fresh ⟨d,o⟩)).exists
  apply sub_eq_zero.mp
  refine v.retire.exhaust (k.reveal p f) two ?_
  intro i
  refine m.quiet P o rfl ?_ p.silent ?_
  · exact v.retire.pin.home
  · exact fun _ => (tags _ _).more (View.free _ (focus_mono le_reveal _))

lemma yield_eq (land : P.F ∈ V.fields) (C p) :
    (m.kite P o).yieldAt (V := V) C p = (m.kite P o).gain C := by
  let k := m.kite P o
  apply le_antisymm _ (k.gain_le _ _ land)
  obtain ⟨w,h,h'⟩ := small_uniform (Function.uncurry k.ink)
  have sm : k.Small (fun _ => w) := ⟨fun _ => h, fun i x => h' (i,x)⟩
  obtain ⟨r,hr,b⟩ := k.cleared_fly C p land ⟨0,_,le_rfl,k.fee sm,.inl rfl,le_rfl⟩
  rw [m.bit_split P o _ (k.ready C p land hr) ⟨_,_,b⟩ (k.fly_tags C p), m.gain]
  refine (k.fly_sub C p land hr (info_map_le (@id (Word I)) Prod.fst)).trans ?_
  simpa [k,kite,Word] using (Spur.bit (L := Bool) (M := I → Bool) (V := V) C o p.s).le


lemma approved (g : Hilt V) {G} (h : m.Gap G) :
    Approved (g.marker m G) := by
  intro ap p
  refine ⟨_,_,?_,m.launches g.P g.o h,
    .inr (m.yield_eq g.P g.o (V := {V with ap}) g.allowed _ _),?_⟩
  · intro i
    change 0 ≤ m.rise G i
    unfold rise
    split
    · exact le_rfl
    · exact zero_le_one.trans h.one_le
  · apply le_of_eq
    simp [Kite.levy,fee,Gem.kite,Hilt.marker,Finset.sum_add_distrib,finsum_eq_sum_of_fintype]
    rw [mul_add,mul_comm (100 * _),Finset.sum_mul,Finset.mul_sum]
    ring

end Literal.Mark

namespace Literal

/-- Sharp warrants for every generated file. -/
theorem funding [VerticalSystem] [SaveAPI] {V : Venue} (P : Set Palette)
    (F : File V) (h : Generated (special P) F) :
    Funded F := by
  apply h.funded
  rintro _ ⟨_,s,rfl⟩
  cases s with
  | spark g b N _ hn =>
    let := g.P.toGrid.die_nonempty hn
    exact (spark_approved g b hn).funded
  | @marker I _ g m G hg =>
    cases nonempty_fintype I
    exact (m.approved g hg).funded

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
