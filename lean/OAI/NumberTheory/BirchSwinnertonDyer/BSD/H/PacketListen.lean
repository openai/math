module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spectral.Spectral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Agree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain

@[expose] public section
noncomputable section

/-!
Reading gates on a ready stock. Each listener test reads into the nonnegative
subring; quiet, level and tag properties transfer directly.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Stock.Ready

open NumberField Packet Gates

variable {F K A : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
    {X : Stock F A} {e : Axis}
    {g : K →ₐ[ℚ] F}

/-- Test readout on a ready stock. -/
def read (r : X.Ready e) (v : FPlace F) :
    (A → 𝓞 K) →+* Spectral.Ring K (X.alg v) e :=
  (X.mic v).readK.codRestrict _ (by
    intro x b hb _
    rw [BandAlg.twistPrism_proj]
    refine (r.behind.page _).zero_readK (neg_pos.mpr hb) (fun q hq => ?_) x
    rw [map_neg,inner_neg_left]
    exact neg_le_neg ((Cell.mem_cut hb.ne).mp hq).le)

variable (r : X.Ready e) (v : FPlace F)
variable {x y : A → 𝓞 K} {J : Band} {m : ℕ}

lemma read_congr (h : X.values.EqOn x y) : r.read v x = r.read v y :=
  Subtype.ext (X.readK_congr v h)

lemma read_val (x : A → 𝓞 K) : (r.read v x).val = (X.mic v).readK x := rfl

lemma read_const (c : 𝓞 K) :
    (r.read v (fun _ => c)).val = Twist.inc _ c :=
  Listener.readK_const ..

lemma read_quiet :
    (X.Agree e v x) ↔
      ∀ I, Spectral.quiet K (X.alg v) e 1 (listen I (r.read v x)) := by
  simp only [Spectral.quiet_iff,Spectral.listen_val _ default,read_val]
  exact r.agrees _ _

lemma read_level (k : ℕ) :
    Spectral.Level k (r.read v x) ↔
      ∀ u : X.QuietPair e v, (v.p.val : 𝓞 K)^k ∣ x u.a - x u.b := by
  simp only [Spectral.Level,Spectral.listen_val _ default,read_val]
  exact (r.agrees_mod _ _ _).symm

lemma read_tag :
    X.Tagged e g J m x ↔ ∀ v I, I.Inside J →
      Spectral.tag (X.alg v) e (hue v g) m (listen I (r.read v x)) := by
  simp only [Spectral.tag_iff,Spectral.listen_val _ default,read_val]
  exact ⟨fun h v => h v default,Tagged.of_page default⟩

variable {D : ℕ} {b : A → 𝓞 K} {z : ℕ → A → 𝓞 K}

lemma token_quiet
    (h : Token.Valid m D (r.read v b) (fun s => r.read v (z s)) (r.read v y))
    (hz : ∀ s, Token.Paid s → X.Agree e v (z s)) :
    X.Agree e v (fun a => y a - (D : 𝓞 K)^Token.root m * b a) := by
  have hh : X.Agree e v (y - (D : A → 𝓞 K)^Token.root m * b) := by
    rw [r.read_quiet,map_sub,map_mul,map_pow,map_natCast]
    exact h.quiet _ (fun s hs => (r.read_quiet v).mp (hz s hs))
  intro u
  simpa using hh u

lemma token_tag
    (h : ∀ v, Token.Valid m D (r.read v b) (fun s => r.read v (z s)) (r.read v y))
    (I : Band) (cover : J.sub (Token.window (Token.root m) I))
    (paid : ∀ s, Token.Paid s → ∃ K', (Token.window s I).Inside K' ∧
      X.Tagged e g K' 1 (fun a => (D : 𝓞 K) * b a + z s a)) :
    X.Tagged e g J m y := by
  refine (r.read_tag).mpr (fun v U hU => ?_)
  refine Gates.Ink.on_sub _ ?_ ((h v).tag _ I ?_)
  · exact ⟨cover.1.trans hU.1.le,hU.2.le.trans cover.2⟩
  · intro s hs
    obtain ⟨K',hi,t⟩ := paid s hs
    have t' : X.Tagged e g K' 1 ((D : A → 𝓞 K) * b + z s) := t.congr (by intro; simp)
    have h' := r.read_tag.mp t' v _ hi
    rw [map_add,map_mul,map_natCast] at h'
    exact h'

open PrefixGate

variable {p : ℕ} {c : 𝓞 K} {xs : Fin m → A → 𝓞 K} {N : ℝ}

lemma prefix_tag {k : ℕ}
    (h : ∀ v, Valid p N (r.read v (fun _ => c)) (fun i => r.read v (xs i)) (r.read v y))
    (I K' : Band) (cover : J.sub (band N m I)) (hi : (band N 1 I).Inside K')
    (t : ∀ i, X.Tagged e g K' k (xs i)) :
    X.Tagged e g J (m*k) y := by
  refine r.read_tag.mpr (fun v U hU => ?_)
  let ink := Spectral.tag (X.alg v) e (hue v g)
  refine Gates.Ink.on_sub _ ?_ ((h v).tag (Spectral.scalar (r.read_const ..)) (ink.by k) I ?_)
  · exact ⟨cover.1.trans hU.1.le,hU.2.le.trans cover.2⟩
  · intro i
    change ink (1*k) _
    rw [one_mul]
    exact r.read_tag.mp (t i) v _ hi

lemma prefix_agree [Places K] (hp : PrimeChoice p) (hv : v.p.val = p)
    (hc : Twist.Pin v.p c)
    (h : Valid p N (r.read v (fun _ => c)) (fun i => r.read v (xs i)) (r.read v y))
    {β : Basis K} {k : ℕ}
    (cube : ∀ a ∈ X.values, ∀ i, InCube β (p^k) (xs i a))
    (con : ∀ u : X.QuietPair e v, (p : 𝓞 K)^(m*k) ∣ y u.a - y u.b)
    (i) : X.Agree e v (xs i) := by
  subst p
  have hi := h.level Spectral.Level
    (Spectral.recover hc hp (r.read_const ..)) k ((r.read_level ..).mpr con) i
  intro u
  exact (cube _ u.left i).unique (cube _ u.right i) (by
    rw [Nat.cast_pow]; exact (r.read_level ..).mp hi u)

end Stock.Ready

namespace Packet

open NumberField
variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Small simultaneous uniformizer, as second generator of the radical. -/
theorem exists_pin (p : Nat.Primes) (b : Basis K) :
    ∃ c, Twist.Pin p c ∧ InCube b (p.val^2) c := by
  have np := pow_pos p.2.pos 2
  let x : 𝓞 K := ((p.val^2 : ℕ) : 𝓞 K)
  have ne : x ≠ 0 := Nat.cast_ne_zero.mpr np.ne'
  let I := (Ideal.span {x}).radical
  have hx : x ∈ I := Ideal.le_radical (Ideal.subset_span (by simp))
  obtain ⟨y,hy⟩ := IsDedekindDomain.exists_eq_span_pair hx ne
  have rad : IsRadical I := by
    intro n J h
    rw [Ideal.dvd_iff_le] at h ⊢
    refine le_trans ?_ (Ideal.radical_idem _).le
    intro z hz
    exact ⟨n,h (Ideal.pow_mem_pow hz _)⟩
  have nz : I ≠ ⊥ := by intro h; rw [h] at hx; exact ne hx
  have sq := rad.squarefree nz
  obtain ⟨c,hc,dvd⟩ := InCube.exists_mod b _ np y
  refine ⟨c,?_,hc⟩
  intro v hv
  have hp : v.asIdeal.IsPrime := inferInstance
  have hx' : x ∈ v.asIdeal^2 := by
    dsimp [x]
    rw [← hv,Nat.cast_pow]
    exact Ideal.pow_mem_pow v.p_mem _
  have dif : y - c ∈ v.asIdeal ^ 2 := Ideal.mem_of_dvd _ dvd hx'
  constructor
  · have le : v.asIdeal^2 ≤ v.asIdeal := Ideal.pow_le_self (by decide)
    have le' : I ≤ v.asIdeal := (Ideal.radical_mono
      ((Ideal.span_singleton_le_iff_mem ..).mpr (le hx'))).trans hp.radical.le
    have ym : y ∈ I := hy.symm ▸ Ideal.subset_span (by simp)
    simpa using sub_mem (le' ym) (le dif)
  · intro cm
    have ym := add_mem dif cm
    rw [sub_add_cancel] at ym
    have le : I ≤ v.asIdeal^2 := by
      rw [hy, Ideal.span_le]
      exact Set.pair_subset_iff.mpr ⟨hx',ym⟩
    rw [pow_two] at le
    exact hp.ne_top (Ideal.isUnit_iff.mp (sq _ (Ideal.dvd_iff_le.mpr le)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
