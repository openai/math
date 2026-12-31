module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Elementary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Adjust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite

/-!
# A copy rebate and marker floor

First we claim a rebate (deficit increase) when copying a subsymbol.
Then price marker noise bits using the p-faced die estimate.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter MeasureTheory NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

lemma view_avg {s t : Raster V L} {c} (p)
    (h : ∀ i, (View.mk p i).Covers s t c) (hs : ∀ σ, (s σ).Nice) (ht : ∀ σ, (t σ).Nice) :
    Reaches through (fun σ => (s σ).avg p - (t σ).avg p) (-c) := by
  intro ε he
  filter_upwards [View.uniform_gap p h _ he] with σ hσ
  suffices (t σ).avg p ≤ (s σ).avg p + (c+ε) by linarith
  rw [Pad.avg,Pad.avg, ← (V.B.mean p).const (c+ε), ← Mean.add]
  refine Mean.mono _ ((ht σ).bounded p) (((hs σ).bounded p).add (HasBound.const _))
    (fun i => ?_)
  rw [← EReal.coe_le_coe_iff,EReal.coe_add, ← (ht σ).sample_eq, ← (hs σ).sample_eq]
  simpa [Pad.pack] using Probe.price_mono (hσ (i,i,0))

variable {A : Stack V L} {x y : Code L} {b : Post} {T : Teller V} {c : ℝ}

def Rebate (A : Stack V L) (b : Post) (x : Code L) (p : Nat.Primes) (r : ℝ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ fee, r ≤ D * energy A b x - fee ∧
    ∀ i, (View.mk p i).Covers (focus A b.clock)
      (dot (V.ap.site (D • b.pole.axis)) x) fee

variable [Nonempty L]

lemma Rebate.loss {p r} (h : Rebate A b x p r) (k : Budget A c)
    (pin : Pin A b x) {n} (f : Fresh A b n) :
    Reaches through (fun σ => ((reveal A b x n) σ 0).loss p - (A σ 0).loss p) r := by
  obtain ⟨D,hD,fee,hr,w⟩ := h
  have heat := view_avg (s := plate A) (c := fee) p
    (fun i => (show (View.mk p i).Covers (plate A) (stream b x D) fee from by
      rw [stream_eq, View.covers_vert_iff]; exact w i).keep)
    k.sound.base (fun σ => query_nice (b := b) (x := x) k.sound σ D)
  have rate := Reaches.of_tendsto (pin.tends k.sound hD)
  have tail := ((postage_copy b x).fits pin f).loss_gain k p hD
  simp_rw [fitted_copy] at tail
  intro ε he
  filter_upwards [(tail.add (heat.add rate)) ε he] with σ hσ
  change _ ≤ ((reveal A b x n) σ 0).loss p - _ +
    (((A σ 0).avg p - (query A b x σ D).avg p) + _) at hσ
  unfold increment at hσ
  unfold Pad.loss at hσ ⊢
  linarith


lemma collect_rebate [SaveAPI] (p : Till T A b x c) (le : y ≤ x)
    (S : Finset Nat.Primes) (r : Nat.Primes → ℝ) (h : ∀ q ∈ S, Rebate A b y q (r q)) :
    ∃ B, Tail A B b x y ∧ Till T B b x (c - ∑ q ∈ S, r q) := by
  obtain ⟨m,_,_,_,U,j,k,a,u,g⟩ := p.purse
  rw [Multiset.singleton_add] at a u
  obtain ⟨n,⟨f,z⟩,hn⟩ := (((p.sound.fresh b).and (a.disclose le)).and (eventually_ge_atTop m)).exists
  let B := reveal A b y n
  have py := p.pin.mono le
  have v := k.attach_gain ((postage_copy b y).afford py f k.sound) (ink_copy ⟨u.head.1,le.trans u.head.2⟩ hn) S r
    (fun q hq => (h q hq).loss k.budget py f)
  have t : Purse T B {⟨b,x,energy A b x - energy A b y⟩} (c - ∑ q ∈ S, r q) :=
    ⟨_,_,_,_,U,_,v,by rw [Multiset.singleton_add]; exact z.retire,
     by rw [Multiset.singleton_add]; exact u.tail.cons u.head,(g.more le_reveal).cost (by linarith)⟩
  refine ⟨B,⟨le_reveal,by rw [t.singleton_energy,sub_add_cancel],
    fun _ => py.silent,?_⟩, t.till⟩
  intro z lz
  exact (postage_copy b y).reduce p.sound py (p.pin.mono lz) f f


namespace View.Roll

variable {w : View V} {s : Raster V L} {o : Pole} {a Z : ℝ} {C : Cone} {z : L → ℤ}
  [SaveAPI]

lemma covers (h : w.Roll s o a Z z)
    (k : w.Typed s o C (info z)) (ha : 0 < a) (hZ : 0 ≤ Z)
    (hz : ∀ l, z l ∈ Set.Ico 0 (w.p.val : ℤ)) :
    w.Covers s (dot (V.ap.site ((Z/a) • o.axis)) (info z))
      (C.arch * ((Z/a) * log w.p.val - Z * (1/a - 1/(w.p.val*a)))) := by
  let D := Z/a
  have hd : 0 ≤ D := div_nonneg hZ ha.le
  let B : Band := ⟨a,w.p.val*a,ha,lt_mul_of_one_lt_left ha w.p_gt⟩
  let S := B.patch o (broadView C)
  have ms : MeasurableSet S := B.patch_meas ..
  have sub : S ⊆ slab o.axis a (w.p.val*a) := by
    intro q hq
    simpa only [slab,Set.mem_ofPred_eq,o.inner_axis,abs_of_pos hq.1.1] using! hq.2
  let g q := ENNReal.ofReal (D * o.v q - Z)
  apply forward h.1 ha hz (g := S.indicator g)
  · refine ⟨.indicator (by unfold g; fun_prop) ms, ?_⟩
    rw [lintegral_indicator ms,Measure.restrict_restrict ms,
      Set.inter_eq_self_of_subset_left sub,
      show log (w.p.val : ℝ) = B.toll by simp [Band.toll,B, mul_div_cancel_right₀ _ ha.ne']]
    exact B.tollage_clears o (broadView C) hd hZ (by rw [div_mul_cancel₀ _ ha.ne'])
  have ty : w.Typed s o C (info fun i => (z i : 𝓞 ℚ)) :=
    k.mono (info_map_le z (fun i => (i : 𝓞 ℚ)))
  filter_upwards [ty.off] with q hq sq
  by_cases inC : q ∈ C.wedge o
  · have ins : q ∈ S := ⟨inC, by
      simpa only [slab,Set.mem_ofPred_eq,o.inner_axis,abs_of_pos inC.1] using! sq⟩
    rw [Set.indicator_of_mem ins]
    exact h.inside hd sq
  rw [tsub_eq_zero_of_le (hq inC _ _).bound]
  exact zero_le

end View.Roll


/-- Template for a marker lane. -/
structure Mint (I : Type) where
  P : Palette
  o : Pole
  C : Cone
  a : I → ℝ
  ha (i) : 0 < a i
  n : I → ℕ
  hn (i) : 0 < n i
  root : I
  lt {i} : i ≠ root → a root < a i

namespace Mint

abbrev Coin (I : Type) := Bool × (I → Bool)

-- General coin mechanics
section

variable {I : Type}

def bit (x : Coin I) : ℤ := x.1.toNat
def noise (i : I) (x : Coin I) : ℤ := (x.2 i).toNat

omit [VerticalSystem] [Finite L] [Nonempty L] in
lemma coin_code (x : L → Coin I) :
    info x ≤ info (bit ∘ x) ⊔ ⨆ i, info (noise i ∘ x) := by
  apply (info_le_sup ..).mpr
  intro l k hb hx
  have inj : Function.Injective Bool.toNat := by rintro (_|_) (_|_) <;> simp
  refine Prod.ext ?_ (funext fun i => ?_)
  · apply inj
    simpa [bit] using (show bit (x l) = bit (x k) from hb)
  · apply inj
    simpa [noise] using (show noise i (x l) = noise i (x k) from
      (le_iSup (fun i => info (noise i ∘ x)) i) hx)

end

variable {I : Type} (m : Mint I)

section
omit [VerticalSystem]

lemma bit_range (j : Coin I) : bit j ∈ Set.Ico 0 2 := by
  unfold bit; cases j.1 <;> norm_num
lemma noise_range (i) (j : Coin I) : noise i j ∈ Set.Ico 0 2 := by
  unfold noise; cases j.2 i <;> norm_num

def slug (i : I) (j : Coin I) : 𝓞 m.P.F :=
  2 ^ m.n i * (bit j : 𝓞 m.P.F) + (noise i j : 𝓞 m.P.F)

def Z (i : I) : ℝ := m.n i * log 2
lemma Zpos (i : I) : 0 < m.Z i :=
  mul_pos (by exact_mod_cast m.hn i) (Real.log_pos (by norm_num))

lemma grade_two {p : Nat.Primes} (hp : p.val = 2) : Grade (2 : Cp p) (log 2) := by
  have h := norm_algebraMap (Cp p) (p.val : Padic p)
  rw [map_natCast,norm_one,mul_one,Padic.norm_p] at h
  rw [Grade,Real.exp_neg,Real.exp_log (by norm_num)]
  simpa [hp] using h.le


end

structure Stamp (s : Raster V L) (f : L → Coin I) : Prop where
  typed (w : View V) : w.Typed s m.o m.C (info f)
  tag (w : View V) (i) :
    w.Tag s m.P m.o (m.a i) (2*m.a i) 1 (m.slug i ∘ f)

namespace Stamp

variable {m} {f : L → Coin I} {s : Raster V L} (h : m.Stamp s f)
include h

lemma keeps {M : Type} [Finite M] [Nonempty M] {t : Raster V M} {g}
    (kg : Keeps s t g (info f)) :
    m.Stamp t (f ∘ g) :=
  ⟨kg.typed le_rfl h.typed,
    fun w i => kg.tag (info_map_le ..) (fun z => h.tag z i) w⟩

variable [SaveAPI] {w : View V}

lemma more {t} (le : s ≤ t) : m.Stamp t f :=
  h.keeps (.more le)

lemma depth (p : w.p.val = 2) (i) :
    w.Roll s m.o (m.a i) (m.Z i) (noise i ∘ f) := by
  have tag := h.tag w i
  rw [← show (w.p.val : ℝ) = 2 from by exact_mod_cast p] at tag
  apply tag.roll ((h.typed w).home.comp _) 1
  intro l
  simp [slug,map_ofNat]
  have b : Grade (bit (f l) : Cp w.p) 0 := by
    rw [bit]
    cases (f l).1 <;> simp [Grade]
  simpa [Z] using ((grade_two p).pow (m.n i)).mul b

lemma quiet_noise (p : w.p.val = 2) (i) :
    w.Quiet s m.o (info (noise i ∘ f)) :=
  (h.depth p i).quiet (m.ha i) (m.Zpos i) (by simpa [p] using fun l => noise_range i (f l))


variable [Finite I]

lemma quiet (p : w.p.val = 2) (hb : w.Quiet s m.o (info (bit ∘ f))) :
    w.Quiet s m.o (info f) :=
  (hb.sup (.iSup (h.quiet_noise p))).mono (coin_code f)

lemma quiet_of_noise (p : w.p.val = 2) (i)
    (k : w.Silent s m.o (info (noise i ∘ f))) :
    w.Quiet s m.o (info f) := by
  apply h.quiet p
  suffices w.Roll s m.o (m.a i) 1 (bit ∘ f) from
    this.quiet (m.ha i) zero_lt_one (by simpa [p] using fun l => bit_range (f l))
  have tag := h.tag w i
  rw [← show (w.p.val : ℝ) = 2 from by exact_mod_cast p] at tag
  let z := (fun n : ℤ => (n : 𝓞 m.P.F)) ∘ (noise i ∘ f)
  have silent : w.Silent s m.o (info z) := k.mono (info_map_le ..)
  apply (tag.sub silent.tag).roll ((h.typed w).home.comp _) (2 ^ m.n i)⁻¹
  intro l
  simp [slug,z,map_ofNat]


end Stamp

def cap := m.C.arch * log 2

def rate := m.Z m.root / m.a m.root

def base := m.C.arch * m.Z m.root / (2*m.a m.root)

def floor (e : ℝ) := m.base - m.rate * (m.cap - e)

variable {n : ℕ}

def Stamps (s : Raster V L) (f : L → Fin n → Coin I) :=
  ∀ j, m.Stamp s (col f j)

variable {m} {f : L → Fin n → Coin I}

lemma Stamps.keeps {M : Type} [Finite M] [Nonempty M] {s : Raster V L}
    (h : m.Stamps s f) {t : Raster V M} {g} (k : Keeps s t g (info f)) :
    m.Stamps t (f ∘ g) :=
  fun j => (h j).keeps (k.mono (col_le _ j))

variable [SaveAPI]

lemma Stamps.more {s t : Raster V L} (h : m.Stamps s f) (le : s ≤ t) :
    m.Stamps t f := h.keeps (.more le)

def noises (i : I) (x : Fin n → Coin I) (j) := noise i (x j)

variable [Finite I] {d : Clock} (h : m.Stamps (focus A d) f) (p : Till T A ⟨d,m.o⟩ (info f) c)
include h p

lemma spent (i) :
    energy A ⟨d,m.o⟩ (info (noises i ∘ f)) = energy A ⟨d,m.o⟩ (info f) := by
  obtain ⟨B,t,q⟩ := p.reveal (info_map_le f (noises i))
  rw [← t.split,q.exhaust two,zero_add]
  intro k
  rw [info_col]
  exact .iSup fun j => (h.more t.focus j).quiet_of_noise rfl i ((t.spent _).mono (col_le _ j))

lemma ceiling : energy A ⟨d,m.o⟩ (info f) ≤ n * m.cap := by
  rw [← spent h p m.root]
  let i := m.root
  obtain ⟨B,e,k,q⟩ := p.sub (info_map_le f (noises i))
  obtain ⟨j,warm⟩ := q.budget.choose_spec.warm two
  let w := (DView.mk two j).view
  have ty (r) : w.Typed (focus B e) m.o m.C (info (col (noises i ∘ f) r)) :=
    k.typed (col_le _ r) (fun v => ((h r).typed v).mono (info_map_le (col f r) (noise i))) w
  have bill := q.till.ready.bill warm (.join fun r =>
    (ty r).int zero_le_one (by decide : 0 < 2)
      ⟨0,by simpa [col,noises] using fun l => noise_range i (f l r)⟩)
  dsimp at bill
  rw [q.singleton_energy] at bill
  simpa [cap] using bill



lemma floor_le {e} (he : energy A ⟨d,m.o⟩ (info f) = n * e) :
    n * m.floor e ≤ c := by
  let i := m.root
  have r : Rebate A ⟨d,m.o⟩ (info (noises i ∘ f)) two (n * m.floor e) := by
    let a := m.a i
    let Z := m.Z i
    have ha := m.ha i
    have hz := m.Zpos i
    refine ⟨m.rate,div_nonneg hz.le ha.le,
      n * (m.C.arch * ((Z/a) * log 2 - Z * (1/a - 1/(2*a)))),?_,fun j => .join (fun k => ?_)⟩
    · rw [spent h p,he]
      refine le_of_eq ?_
      dsimp [floor,rate,cap,base,a,Z,i]
      ring
    · let w := View.mk two j
      have v := ((h k).depth (w := w) rfl i).covers
        (((h k).typed w).mono (info_map_le ..)) ha hz.le (fun l => noise_range i (f l k))
      rw [show w.p.val = 2 from rfl,Nat.cast_ofNat] at v
      exact v
  obtain ⟨_,_,q⟩ := collect_rebate p (info_map_le f (noises i)) {two} (fun _ => n * m.floor e)
    (by simpa using r)
  simpa using q.nonneg

end Mint

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
