module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Sun

/-!
# Sampling at low coefficients

When the speed at time x is sufficiently high, one can tune an
arbitrarily narrow Beat to read off scalars. Works locally around x,
given any resonant console wide enough to fit this Beat. At low
coefficients no error space is needed.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {u : Pitch}

open Phase

/-- A sampling stencil. -/
structure Beat where
  d : ℝ
  dst : NonemptyInterval ℝ
  pos : 0 < d
  sep : d ≤ dst.fst
  width : d ≤ dst.length
  short : dst.length ≤ 1

namespace Beat
variable (b : Beat)

lemma fits (ha : b.dst.snd ≤ u.aperture) : b.dst ≤ u.span :=
  ⟨b.pos.le.trans b.sep,ha⟩

lemma clip (h : b.dst ≤ u.span) : u.clip b.d = b.d :=
  u.clip_eq b.pos.le (b.sep.trans (b.dst.fst_le_snd.trans h.2))

lemma length (h : b.dst ≤ u.span) : (u.head b.d).length = b.d := by
  rw [Pitch.length_head,b.clip h]

def Fit (q) := b.dst.fst < q ∧ b.d + q < b.dst.snd

lemma tune {l r q : ℝ} (hq : 0 < q) (hl : l < q) (hr : q < r) :
    ∃ b : Beat, b.Fit q ∧ l ≤ b.dst.fst ∧ b.dst.snd ≤ r := by
  obtain ⟨d,hd,hd'⟩ := exists_between (show (0:ℝ) <
      min (min (q-l) ((r-q)/2)) (min (q/2) (1/3)) from
    lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by norm_num)))
  simp only [lt_min_iff] at hd'
  refine ⟨⟨d,⟨(q-d,q+2*d),by linarith⟩,hd,
    by change d ≤ q-d;linarith,
    by change d ≤ _ - _;linarith,
    by change q+2*d-(q-d) ≤ 1;linarith⟩,
    ⟨by exact sub_lt_self _ hd, by change d+q < q+2*d;linarith⟩,
    by change l ≤ q-d; linarith,
    by change q+2*d ≤ r;linarith⟩

lemma big (p : Nat.Primes) (x cap m) :
    ∃ j : ℕ, cap + 1 < wave p j x ∧ m ≤ (p:ℝ)^j := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (max ((cap + 1) / Real.exp (-x)) m) (prime_large p)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hj
  exact ⟨j,by rw [wave,zpow_natCast]; exact (div_lt_iff₀ (Real.exp_pos _)).mp h1,h2.le⟩



end Beat

namespace Actor
open AInf (teich)

abbrev note (A : Actor p X) (a : TiltInt p) := A.scalar (teich a)

lemma twist_teich (A : Actor p X) (j) (a : TiltInt p) :
    A.twist j (teich a) = A.note (phi j a) :=
  congrArg _ (AInf.phi_zpow_teich ..)

omit [Length C] in
lemma residue_zero (hp : (p : End X) = 0) : residue p X = ⊥ := by
  rw [residue,hp]
  exact bot_unique (FM.le_iff.mpr fun {x} hx => by obtain ⟨_,rfl⟩ := mem_reach.mp hx; simp)

end Actor

namespace Beat

variable (b : Beat) (A : Actor p X) (k : Console (Cp p) (End X) u)

def sample (a : TiltInt p) :=
  k.rack b.d (k.tay (TiltInt.sharp a) 1 * k.shift b.dst)

structure Works (j : ℤ) (B) : Prop extends A.Centered k where
  fits : b.dst ≤ u.span
  precise {f} (hf : f ∈ A.space B) (hd : f ∈ k.deg b.d) (a : TiltInt p) :
    k.tay (TiltInt.sharp a) 1 ❯ k.shift b.dst ❯ f = A.note (phi j a) ❯ f

variable {b A k} {j : ℤ}

lemma Works.sample {B} (h : b.Works A k j B) (a) :
    b.sample k a * A.time B = A.note (phi j a) * A.time B := by
  refine act_ext fun f => ?_
  rw [mul_act,mul_act]
  refine Console.rack_value (h.toCentered.space B) b.pos (h.scalar _) ?_ (act_mem_reach ..)
  intro f hf hd
  rw [mul_act,h.precise hf hd]

lemma Fit.near (hp : (p : End X) = 0)
    {x cap} (h : A.Resonates k cap)
    (hq : cap + 1 < wave p j x) (hb : b.Fit (wave p j x)) (hu : b.dst ≤ u.span) :
    ∃ U ∈ 𝓝 x, ∀ B, MeasurableSet B → B ⊆ U → b.Works A k j B := by
  obtain ⟨U,hU,hs⟩ := h.near (w := 1) hb.1 (lt_sub_iff_add_lt'.mpr hb.2) (by linarith)
  refine ⟨U,hU,fun B hm hs' => ⟨h.toCentered,hu,?_⟩⟩
  intro f hf hd a
  have step := hs B hm hs' a (u.head_le b.d) hu b.short (by simp)
    (by rw [Pitch.snd_head,b.clip hu];linarith)
    (FM.mem_inf.mpr ⟨hf,hd⟩)
  rw [Actor.residue_zero hp,sup_bot_eq,sub_act,k.mem_van,map_sub,sub_eq_zero,A.twist_teich] at step
  exact step.trans (k.tay_fix _ (mem_of_le (k.deg_mono (b.width.trans b.short)) ((h.scalar _).deg hd)))

lemma Fit.group {ι : Type*} [Finite ι] {V : ι → C}
    {A : ∀ i, Actor p (V i)} {k : Sun.Keys p V u}
    (hp : ∀ i, (p : End (V i)) = 0)
    {x cap} (h : ∀ i, (A i).Resonates (k i) cap)
    (hq : cap + 1 < wave p j x) (hb : b.Fit (wave p j x)) (hu : b.dst ≤ u.span) :
    ∃ U ∈ 𝓝 x, ∀ B, MeasurableSet B → B ⊆ U → ∀ i, b.Works (A i) (k i) j B := by
  choose U hU hs using fun i => hb.near (hp i) (h i) hq hu
  exact ⟨_,iInter_mem.mpr hU,fun B hm hs' i => hs i B hm (hs'.trans (iInter_subset _ _))⟩

end Beat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
