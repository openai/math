module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Daylight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.SpineDefs

/-!
# Unary spine

Stand at a sufficiently high rail; each step along the rail
is a further lookout. We build a spine of slot evaluations,
with mixed band action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P2 P5.Lie Proj.Hom Hol
variable {C : Context} (B : Bead C) {τ : ℕ}

def bandMat (ht : Small τ) :
    B.steadyRing →ₙ+* Matrix (B.S τ).shape (B.S τ).shape C.R.AQ where
  toFun m := (B.enact m.val τ).matrix
  map_zero' := by rw [ZeroMemClass.coe_zero, B.act_zero ht]; rfl
  map_add' m n := by
    rw [AddMemClass.coe_add, B.act_add ht m.property.1 n.property.1]; rfl
  map_mul' m n := by
    rw [MulMemClass.coe_mul, B.act_mul ht m.property.1 n.property.1]; rfl

def bandMix (ht : Small τ) :
    LC.Mix ArchSector B.steadyRing
      (Matrix (B.S τ).shape (B.S τ).shape (End C.R.W.arch)) where
  int := (NonUnitalRingHomClass.toNonUnitalRingHom (B.daylight ht)).comp
    (LocallyConstant.mapRingHom (Int.castRingHom ℝ)).toNonUnitalRingHom
  coeff := (C.R.W.archAQ.mapMatrix).toNonUnitalRingHom.comp (B.bandMat ht)
  unit := by
    rw [NonUnitalRingHom.comp_apply, NonUnitalRingHom.comp_apply]
    change B.daylight ht (LocallyConstant.mapRingHom (Int.castRingHom ℝ) 1)
      = rm (B.enact 1 τ)
    rw [map_one, B.daylight_one ht, B.act_one ht]
    unfold rm toReal; rw [CategoryTheory.Functor.map_id]; rfl
  commute φ m := B.daylight_act ht (φ.map Int.cast) m

lemma mix_theta (ht : Small τ) (φ f) :
    Commute (B.daylight ht φ) ((B.bandMix ht).act f) :=
  (B.bandMix ht).commute_act
    (fun ψ => (Commute.all φ (ψ.map Int.cast)).map (B.daylight ht))
    (B.daylight_act ht φ) f

abbrev Blend := Sec B.steadyRing

def flow : B.Blend →+* B.Stream :=
  LocallyConstant.mapRingHom B.steadyRing.subtype

lemma flow_apply (f : B.Blend) (γ) : B.flow f γ = (f γ).val := rfl

namespace Lookout

open Filter TopologicalSpace

variable {B} {g h : ℝ} (s : B.Lookout τ g) (t : B.Lookout τ h) (p : Nat.Primes)

structure Links (f : B.Blend) : Prop where
  skims : B.Skims (h-g) (B.flow f)
  rel : (s.port p).Rel (t.port p)
    (fun j => am (B.skim g h j (B.flow f))) ((B.bandMix s.small).act f)

lemma Links.add {s : B.Lookout τ g} {t : B.Lookout τ h} {p : Nat.Primes}
    {a b} (ha : s.Links t p a) (hb : s.Links t p b) : s.Links t p (a+b) := by
  constructor
  · rw [map_add]; exact ha.skims.add hb.skims
  · simp only [map_add, B.skim_add ha.skims hb.skims, am_add]
    exact ha.rel.add hb.rel

lemma links_indicator (U : Clopens ArchSector) (m : B.steadyRing)
    (hf : B.Skims (h-g) (current m.val))
    (hr : (s.port p).Rel (t.port p)
      (fun j => am (B.skim g h j (current m.val))) (rm (B.enact m.val τ))) :
    s.Links t p (LC.indicator U m) := by
  classical
  let φ := LC.indicator U (1:ℤ)
  have e : B.flow (LC.indicator U m) = B.tint φ * current m.val := by
    ext γ
    by_cases k : γ ∈ U <;> simp [φ, flow_apply, LC.indicator_apply, k, tint, current]
  constructor
  · rw [e]
    simpa only [zero_add] using (B.skims_tint φ).mul hf
  · simp only [e, B.skim_mul (B.skims_tint_self h φ) hf, skim_tint, am_comp,
      LC.Mix.act_indicator]
    have eφ : (B.bandMix s.small).proj U = (B.scope φ τ).matrix := B.daylight_int s.small φ
    rw [eφ]
    exact (t.rel_scope p φ).mul hr

lemma eventually_links (f : B.Blend) :
    ∀ᶠ k in atTop, ∀ u : B.Lookout τ k, s.Links u p f := by
  induction f using LC.induction with
  | indicator U m =>
    filter_upwards [s.eventually_motion p m] with k hk u
    exact s.links_indicator u p U m (hk u).1 (hk u).2
  | add _ _ ha hb =>
    filter_upwards [ha,hb] with _ a b u
    exact (a u).add (b u)

lemma rel_flow (f : B.Blend)
    (hf : B.Skims (h-g) (B.flow f))
    (ht : (C.R.lie p).Tame pc (fun j => am (B.skim g h j (B.flow f)))) :
    (s.port p).Rel (t.port p)
      (fun j => am (B.skim g h j (B.flow f))) ((B.bandMix s.small).act f) := by
  intro d _ x X hx
  obtain ⟨k,hk,⟨u⟩,ge⟩ := ((s.eventually_links p f).and
    ((eventually (B := B) t.small).and (eventually_ge_atTop h))).exists
  exact s.desc t p u ge hf ht hx.toColumn ((hk u).rel hx)

end Lookout

structure Rail (τ : ℕ) where
  base : ℝ
  step (k : ℕ) : B.Lookout τ (base + k)

open Filter

lemma rail_at (ht : Small τ) :
    ∀ᶠ b in atTop, ∃ r : B.Rail τ, r.base = b := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (Lookout.eventually (B := B) ht)
  filter_upwards [eventually_ge_atTop a] with b ge
  exact ⟨⟨b,fun k => (ha (b+k) (by linarith [Nat.cast_nonneg (α := ℝ) k])).some⟩,rfl⟩

namespace Rail

variable {B} (r : B.Rail τ) (p : Nat.Primes)

include r in
lemma small : Small τ := (r.step 0).small

abbrev height (k : ℕ) := r.base + k

abbrev slip (k l j) (f : B.Blend) := B.skim (r.height k) (r.height l) j (B.flow f)

lemma diff {d k l : ℕ} (le : k+d ≤ l) : (d:ℝ) ≤ r.height l - r.height k := by
  rw [height,height]
  have : (k:ℝ) + d ≤ l := by exact_mod_cast le
  linarith

structure Allowed (d : ℕ) (f : B.Blend) : Prop where
  skim : B.Skims d (B.flow f)
  tame (k l : ℕ) (le : k+d ≤ l) : (C.R.lie p).Tame pc (fun j => am (r.slip k l j f))

namespace Allowed

variable {r p} {d e : ℕ} {a b : B.Blend}

lemma skims (ha : r.Allowed p d a) {k l : ℕ} (le : k+d ≤ l) :
    B.Skims (r.height l - r.height k) (B.flow a) :=
  ha.skim.mono (r.diff le)

lemma mono (ha : r.Allowed p d a) (le : d ≤ e) : r.Allowed p e a :=
  ⟨ha.skim.mono (by exact_mod_cast le), fun k l h => ha.tame _ _ (by omega)⟩

lemma zero : r.Allowed p d 0 where
  skim := by rw [map_zero]; exact .zero
  tame _ _ _ := by simp only [slip, map_zero, skim_zero, am_zero]; exact .zero

lemma add (ha : r.Allowed p d a) (hb : r.Allowed p d b) : r.Allowed p d (a+b) where
  skim := by rw [map_add]; exact ha.skim.add hb.skim
  tame _ _ le := ((ha.tame _ _ le).add (hb.tame _ _ le)).congr fun j => by
    simp only [slip, map_add, B.skim_add (ha.skims le) (hb.skims le), am_add]

lemma neg (ha : r.Allowed p d a) : r.Allowed p d (-a) where
  skim := by rw [map_neg]; exact ha.skim.neg
  tame _ _ le := (ha.tame _ _ le).neg.congr fun j => by
    apply neg_eq_of_add_eq_zero_right
    unfold slip
    rw [map_neg, ← am_add, ← B.skim_add (ha.skims le) (ha.skims le).neg, add_neg_cancel,
      skim_zero, am_zero]

lemma mul (ha : r.Allowed p d a) (hb : r.Allowed p e b) :
    r.Allowed p (d+e) (a*b) where
  skim := by rw [map_mul, Nat.cast_add]; exact ha.skim.mul hb.skim
  tame k l le := by
    have h : (k+e)+d ≤ l := by omega
    refine ((ha.tame _ _ h).tmul (hb.tame k _ le_rfl)).congr fun j => ?_
    unfold slip
    rw [map_mul, B.skim_mul (ha.skims h) (hb.skims (k := k) le_rfl), am_comp]

end Allowed

def allow (d : ℕ) : AddSubgroup B.Blend where
  carrier := {f | r.Allowed p d f}
  zero_mem' := Allowed.zero
  add_mem' := Allowed.add
  neg_mem' := Allowed.neg

@[instance_reducible]
def spine : Spine (C.R.lie p) B.steadyRing (B.S τ).shape where
  port k := (r.step k).port p
  band := B.bandMat r.small
  theta := B.daylight r.small
  mix := (B.bandMix r.small).act
  allowed := r.allow p
  slot k l j f := (r.slip k l j f).rational.matrix

lemma mix_one : (r.spine p).mix 1 = (B.S τ).real.proj := by
  rw [← B.daylight_one r.small]
  refine ((B.bandMix r.small).act_one.trans (B.bandMix r.small).unit.symm).trans ?_
  change B.daylight r.small (LocallyConstant.mapRingHom (Int.castRingHom ℝ) 1) = _
  rw [map_one]

variable {I : Type} {u : I → ℝ} {d : ℕ}

lemma pace {f : I → B.Blend} (hf : ∀ i, B.Skims d (B.flow (f i)))
    (ht : ∀ (k l : ℕ), k+d ≤ l → (C.R.lie p).Tame (paced u)
      (fun z => am (r.slip k l z.2 (f z.1)))) :
    (r.spine p).Pace u d f where
  tame := ht
  mem i := ⟨hf i, fun k l le =>
    ((ht k l le).reindex (fun j => (i,j))).mono (.add (.const pc |u i|) (.refl _))⟩

lemma pace_nice {f : I → B.Blend} (hf : ∀ i, B.Skims d (B.flow (f i)))
    (ht : ∀ (k l : ℕ), k+d ≤ l → Nice (.basic (paced u))
      (fun z => r.slip k l z.2 (f z.1))) :
    (r.spine p).Pace u d f :=
  r.pace p hf (fun k l le => (ht k l le).am p)

open P3 TopologicalSpace

lemma pace_piece (U : I → Clopens ArchSector) {m : I → B.Move} {e : I → Pole}
    (hm : TidyMotion C.R.plot (.basic (paced u)) (fun z => m z.1))
    (he : WidthOK (.basic (paced u)) (fun z => e z.1))
    (ad : ∀ i, (m i).Admits (e i))
    (le : ∀ i γ, γ ∈ U i → e i (label γ) ≤ d)
    {f : I → B.Blend} (eq : ∀ i, B.flow (f i) = B.piece (U i) (m i)) :
    (r.spine p).Pace u d f := by
  refine r.pace_nice p (fun i => ?_) (fun k l kl => ?_)
  · rw [eq]
    exact B.skims_piece fun γ mem => ((ad i).atFee _).mono (le i γ mem)
  · simp only [slip, eq]
    exact B.nice_piece (runs_paced u) (fun z => U z.1) hm (fun _ => ad _) he
      (fun _ γ mem => (le _ γ mem).trans (r.diff kl))

lemma pace_sector (U : I → Clopens ArchSector)
    {f : I → B.Blend} (eq : ∀ i, B.flow (f i) = B.piece (U i) 1) :
    (r.spine p).Pace u 0 f :=
  r.pace_piece p U (m := fun _ => 1) (e := fun _ => 0) (B.tidy_steady 1 (paced u)) (.const ..) (fun _ => .one)
    (fun _ _ _ => Nat.cast_nonneg 0) eq

lemma toll_skims {k l : ℕ} {f} (hf : (r.spine p).toll k l f) :
    B.Skims (r.height l - r.height k) (B.flow f) :=
  Allowed.skims (p := p) (d := l-k) hf.2 (by have := hf.1; omega)

instance : (r.spine p).Laws where
  regular k := (r.step k).regular p
  split k := by rw [mix_one]; exact (r.step k).split p
  mix_const := (B.bandMix r.small).act_const
  mix_int := (B.bandMix r.small).act_int
  commute := B.mix_theta r.small
  allow_mono := fun _ _ le _ h => Allowed.mono h le
  allow_mul := Allowed.mul
  one := r.pace_sector p (fun _ => ⊤) fun _ => by rw [map_one,piece_top]; rfl
  slot_add {k l f g} j hf hg := by
    change (r.slip k l j (f+g)).rational.matrix = _
    rw [slip, map_add, B.skim_add (r.toll_skims p hf) (r.toll_skims p hg),
      rational, Functor.map_add]
    rfl
  slot_mul {k l m f g} j hf hg := by
    change (r.slip k m j (f*g)).rational.matrix = _
    rw [slip, map_mul, B.skim_mul (r.toll_skims p hf) (r.toll_skims p hg),
      rational, Functor.map_comp]
    rfl
  rel {k l f} hf := (r.step k).rel_flow (r.step l) p f (r.toll_skims p hf)
    ((show r.Allowed p (l-k) f from hf.2).tame k l (by have := hf.1; omega))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
