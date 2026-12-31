module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Node.Wizard
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Soprano
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Crop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.GleamCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cowl

/-!
# Actual rational decoder

Gauges and fog on unary patch caps, read off from scalar caps at the
same width. The rational decoders themselves are defined on arbitrary
menus and twist, so also work on voltages e.g. paid caps, but reading
fog is only needed at a bank about its own root.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP
open scoped LiftChain Tower
open Lab

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

abbrev cell (X : Warp R (Paint K)) (x : ℕ) (L : Set (Paint K)) :
    Node K R := ⟨X,L,x⟩

/-- Scalar cap as a filtered cell. -/
def solo (g : Gleam p X (tack K)) (x L) (d : Holes) :
    Soprano R p (((cell X x L).Tail d (tuner p) x).L p) where
  g := ((cell X x L).Tail d (tuner p) x).gauge p
  fog := (cell X x L).fog p d (tuner p) x
  act := Node.sights (N := cell X x L) (g.capOne x L _)

structure PitchBand (b : Panel p) (lo hi : ℝ) : Prop where
  pitch : b.tone.Pitch lo hi
  pos : 0 < lo
  nn : 0 ≤ hi
  ratio : hi ≤ (4*p)*lo

lemma pure_solo {b : Panel p} {lo hi : ℝ} (z : PitchBand b lo hi)
    (g : Gleam p X (tack K)) (speed : ∀ m i, (g.lit m i).Speed)
    {x L T} (h : (cell X x L).Handle p T) (d) :
    (solo g x L d).Pure b (lo * Real.log p) (hi * Real.log p) := by
  have w : (cell X x L).Wizard p d x (g.capOne x L _) :=
    ⟨fun m => ⟨_,speed m x,fun r => g.capOne_f x L _ r m⟩⟩
  exact ⟨fun t => ((g.capOne x L _ t).cycles 0).gain_L p,
    fun t r _ _ => w.stable t r,
    (w.gaze h z.pitch z.pos z.nn h.axis zero_lt_one).iso,
    w.climb h z.pitch z.pos z.nn⟩

variable {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {S : Finset VPlace}
  {T : ENV.Staff X I} {U : ENV.Shader p I} {O : ENV.Coat U T}
  (c : O.Crew ρ S)

/-- Read rational cycles at the patch unary timer. -/
def pluck (c : O.Crew ρ S) (x a b L d) :
    (((T.patch x a b).cap [timer p (tack K x)] L d).cycles 0).L p ≃ₗ[R]
    (I → ((X.cap [timer p (tack K x)] L d).cycles 0).L p) :=
  readL p (fun i => (c.dec x a b L d i).cycles 0) (by
    intro m
    change Bijective (LinearMap.pi fun i => ((c.dec x a b L d i).f m).cycles 0)
    simp only [c.dec_f]
    exact O.dec_cycles_bij _ _ _ _ ((c.ok x a b).good m) L d 0)

lemma pluck_apply (x a b L d z i) :
    pluck c x a b L d z i = ((c.dec x a b L d i).cycles 0).L p z := readL_apply ..


lemma pluck_to (x a b) {L L' d d'}
    (j : ∀ m, ((T.patch x a b).F m).CapTo
      [timer p (tack K x)] L d [timer p (tack K x)] L' d')
    (k : ∀ m, (X.F m).CapTo
      [timer p (tack K x)] L d [timer p (tack K x)] L' d')
    (z i) :
    pluck c x a b L' d' ((((T.patch x a b).capMap j).cycles 0).L p z) i =
      ((X.capMap k).cycles 0).L p (pluck c x a b L d z i) := by
  rw [pluck_apply,pluck_apply, ←LinearMap.comp_apply, ←LinearMap.comp_apply
    (f := ((X.capMap k).cycles 0).L p), ←Tower.Hom.comp_L, ←Tower.Hom.comp_L]
  refine congrArg (fun f => Tower.Hom.L f p z) ?_
  ext m y
  apply Subtype.ext
  change ((c.dec x a b L' d' i).f m).f _ = (k m).map.f (((c.dec x a b L d i).f m).f _)
  rw [c.dec_f,c.dec_f]
  exact O.decode_to x a b m _ _ (j m) (k m) i _

abbrev listen (c : O.Crew ρ S) (x a b L d) :
    ((cell (T.patch x a b) x L).Tail d (tuner p) x).L p ≃ₗ[R]
    (I → ((cell X x L).Tail d (tuner p) x).L p) :=
  pluck c x a b L _

variable {x : ℕ} {a b : ℝ} {L L' : Set (Paint K)} {d e : Holes}


lemma listen_up (x a b L) (h : d ≤ e) (z i) :
    listen c x a b L d
      ((((cell (T.patch x a b) x L).up h).tail (tuner p) x).L p z) i =
      (((cell X x L).up h).tail (tuner p) x).L p (listen c x a b L e z i) := by
  have hd : -drip K x e ≤ -drip K x d := neg_le_neg (drip_mono K x h)
  exact pluck_to c x a b
    (fun _ => Fabric.capUpTo _ _ _ hd)
    (fun _ => Fabric.capUpTo _ _ _ hd) z i

lemma listen_crop (j : (cell (T.patch x a b) x L).Crop L') (k : (cell X x L).Crop L')
    (d z i) :
    listen c x a b L' d (j.shear p d (tuner p) z) i =
      k.shear p d (tuner p) (listen c x a b L d z i) := by
  exact pluck_to c x a b
    (fun m => (j m).capTo _ _) (fun m => (k m).capTo _ _) z i


variable (g : Gleam p X (tack K))

lemma listens {T₀}
    (j : (cell (T.patch x a b) x L).Handle p T₀) (k : (cell X x L).Handle p T₀) :
    (solo g x L d).Reads (((cell (T.patch x a b) x L).Tail d (tuner p) x).gauge p)
      ((cell (T.patch x a b) x L).fog p d (tuner p) x)
      (listen c x a b L d) := by
  refine ⟨by unfold listen pluck; exact iso_readL _ _ _,fun r hr z => ?_⟩
  let e := d + Finsupp.single (tuner p).v r
  have h : d ≤ e := le_add_of_nonneg_right (Finsupp.single_nonneg.mpr hr)
  have eq : e (tuner p).v - d (tuner p).v = r := by simp [e]
  change _ ↔ ∀ i, _ ∈ (cell X x L).fog p d (tuner p) (cell X x L).x r
  rw [k.fog_eq_up (u := tuner p) h eq]
  change z ∈ (cell (T.patch x a b) x L).fog p d (tuner p) (cell (T.patch x a b) x L).x r ↔ _
  rw [j.fog_eq_up (u := tuner p) h eq]
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨_,(listen_up c x a b L h y i).symm⟩
  · intro hz
    choose y hy using hz
    obtain ⟨v,rfl⟩ := (listen c x a b L e).surjective y
    exact ⟨v,(listen c x a b L d).injective (funext fun i =>
      (listen_up c x a b L h v i).trans (hy i))⟩



lemma apply_L_square {A B C D : Tower R} {i : A ⟶t B} {j : A ⟶t C}
    {k : B ⟶t D} {l : C ⟶t D}
    (h : k.comp i = l.comp j) (p : ℕ) (z) :
    k.L p (i.L p z) = l.L p (j.L p z) := by
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L, h,Tower.Hom.comp_L]
  rfl

lemma solo_crop (k : (cell X x L).Crop L') (d t z) :
    k.shear p d (tuner p) ((solo g x L d).act t z) =
      (solo g x L' d).act t (k.shear p d (tuner p) z) := by
  have e := g.capAct_to x (fun m => (X.F m).capSeen_of_mem (List.mem_cons_self ..))
    (fun m => (X.F m).capSeen_of_mem (List.mem_cons_self ..))
    (fun m => (k m).capTo [timer p (tack K x)] (-drip K x d)) t
  have h := congrArg (LiftChain.Hom.cycles · 0) e
  change ((((k.beam d).tail (tuner p) x).comp ((g.capOne x L _ t).cycles 0)) =
    (((g.capOne x L' _ t).cycles 0).comp ((k.beam d).tail (tuner p) x))) at h
  exact apply_L_square h p z

abbrev vitalZ (g : Gleam p X (tack K)) (c : O.Crew ρ S) (b : Panel p) (x a t L d) :=
  (solo g x L d).z b (listen c x a t L d)


lemma vitalZ_crop (t : Panel p) (j : (cell (T.patch x a b) x L).Crop L')
    (k : (cell X x L).Crop L') (d z) :
    j.shear p d (tuner p) (vitalZ g c t x a b L d z) =
      vitalZ g c t x a b L' d (j.shear p d (tuner p) z) := by
  refine (listen c x a b L' d).injective (funext fun i => ?_)
  unfold vitalZ
  rw [listen_crop c j k,Soprano.z_apply,Soprano.z_apply,listen_crop c j k]
  exact solo_crop ..


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
