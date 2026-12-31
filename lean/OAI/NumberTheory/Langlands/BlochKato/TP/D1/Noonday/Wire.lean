module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lantern

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday.Laws
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Interlace

/-!
# Cap identities for D1
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday

open Local Studio Function
open scoped DC
open ENV

section
open Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {J : Set D} {r d t : D}

lemma capR (S) (g : G.Op H J r) (f : F.Op G J 0) (h : d+r ≤ t) :
    (g.putR f).capMap S h = (g.capMap S h).comp (f.capDiag S d) := by
  rw [Op.putR, Op.capMap_pay]
  exact Op.capMap_comp _ _ _ _ _

lemma capL (S) (g : G.Op H J 0) (f : F.Op G J r) (h : d+r ≤ t) :
    (g.putL f).capMap S h = (g.capDiag S t).comp (f.capMap S h) := by
  rw [Op.putL, Op.capMap_pay]
  exact Op.capMap_comp _ _ _ _ _

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]
  {E : Point} {X : Warp E.R (Paint K)}
  {S : Shader p Unit} {T : ENV.Staff X Unit}
  (g : Gleam p X (tack K)) (O : Coat S T)

local notation:max "Γ" v:arg => DC.Hom.cycles v 0
local notation "time" x:arg => timer p (tack K x)

variable (m x : ℕ)
local notation "D" => today p T

abbrev lampCap (p : ℕ) (T : ENV.Staff X Unit) (m y : ℕ) (N J d) :=
  (((today p T).lamp y J).op m).capDiag N d

omit [Fact p.Prime] in
lemma lamp_eq (N J d v) :
    (lampCap p T m x N J d).f v =
      ((((T.light x).op m).cut (Set.empty_subset J)).capDiag N d).f
        ((((X.F m).powSpokes Unit).capInl N J d ()).f v) := by
  unfold lampCap Day.lamp
  rw [Warp.CoOp.cut_op, Warp.CoOp.putR_op, Fabric.Op.cut_putR]
  have eq : ((((X.powSpokes Unit).incl ∅ ()).op m).cut (Set.empty_subset J)) =
      ((X.F m).powSpokes Unit).inl J () := Fabric.Spokes.restrict_inl _ _ _
  rw [eq, Fabric.Op.capDiag, capR]
  rfl

lemma beam_eq (y : ℕ) (e : Seam K) (c : ℝ) {d₁ r d : Paint K}
    (pay : d₁ + r ≤ d) (v) :
    (beam O m x y e c pay).f v =
      (O.dec x c 0 m {seam x y e} d ()).f
        ((((T.move x y e c 0 0 0 r).op m).capMap [time x] pay).f
          ((lampCap p T m y [time x] {seam x y e} d₁).f v)) := by
  unfold beam glow Fabric.Op.cut
  rw [Fabric.Op.restrict_refl, capR]
  rfl

/-- Action at a guarded timer on caps. -/
abbrev action {x m} {N} {J : Set (Paint K)}
    (q : (X.F m).CapGuard (time x) N J) (d) :=
  (g.lit m x).capAct (q.capSeen d)

/-- Unit decode at cutoff c. -/
abbrev digit {x m} {N} {J : Set (Paint K)}
    (c) (q : (X.F m).CapGuard (time x) N J) (d) :=
  O.decode x c 0 m q d ()

/-- Decoded leg formula. -/
def LegCut {x m} {N} {J : Set (Paint K)} (a c : ℝ)
    (q : (X.F m).CapGuard (time x) N J) (d : Paint K) : Prop :=
  ∀ v, (digit O c q d).f (((rise D m x a c J).capDiag N d).f v) =
    (action g q d (leg p a c)).f ((digit O a q d).f v)

lemma decode_bij (c : ℝ) (ok : ((O.probe x c 0) m).OK)
    {N} {J} (q : (X.F m).CapGuard (time x) N J)
    (patch : ((T.patch x c 0).F m).CapGuard (time x) N J) (d) :
    Bijective (Γ (digit O c q d)) := by
  have h := O.decode_cycles_bij x c 0 m q ok patch d 0
  constructor
  · intro u v eq
    apply h.injective
    funext i
    cases i
    exact eq
  · intro v
    obtain ⟨u, hu⟩ := h.surjective (fun _ => v)
    exact ⟨u, congrFun hu ()⟩

lemma dec_bij (c : ℝ) (ok : ((O.probe x c 0) m).OK) (J d) :
    Bijective (Γ (O.dec x c 0 m J d ())) :=
  decode_bij O m x c ok (Fabric.capGuard_one _ _ _) (Fabric.capGuard_one _ _ _) d

variable {m x} {a c : ℝ} {J : Set (Paint K)} {d : Paint K}

lemma ascent_of_lace
    (ok : ((O.probe x a 0) m).OK)
    (ok' : ((O.probe x c 0) m).OK)
    (lace : DC.Lace ((rise D m x a c J).diag d) ((rise D m x a c J).capDiag [time x] d)
      (((T.patch x a 0).F m).slotCap _ _ _) (((T.patch x c 0).F m).slotCap _ _ _))
    (cross : LegCut g O a c (Fabric.capGuard_one (X.F m) (time x) J) d) :
    Ascent g O m x a c J d where
  reads v := Subtype.ext ((congrArg (O.dec x c 0 m J d ()).f (lace.comm v)).trans (cross _))
  sound v z h := by
    obtain ⟨u, rfl⟩ := (dec_bij O m x a ok J d).surjective z
    refine (lace.range_cycles v).mpr ⟨u, (dec_bij O m x c ok' J d).injective ?_⟩
    exact (Subtype.ext (cross u)).trans h

lemma action_comm {x y m} {N} {J : Set (Paint K)}
    (qx : (X.F m).CapGuard (time x) N J)
    (qy : (X.F m).CapGuard (time y) N J) (d r s v) :
    (action g qx d r).f ((action g qy d s).f v) =
      (action g qy d s).f ((action g qx d r).f v) :=
  congrArg (fun h => h.f v) (Local.Lit.Comm.cap ((g.clock m).comm x y) (qx.capSeen d) (qy.capSeen d) r s).eq

/-- Decoded lamp given by a y-light. -/
def Gleaming {y m} {N} {J : Set (Paint K)}
    (q : (X.F m).CapGuard (time y) N J) (d : Paint K) : Prop :=
  ∃ u, ∀ v, (digit O 0 q d).f ((lampCap p T m y N J d).f v) = (action g q d u).f v

variable {y : ℕ} {e : Seam K} {t b : ℝ} {r s d₁ d₂ : Paint K}

abbrev pass (T : ENV.Staff X Unit) (m x y : ℕ) (e : Seam K) (b t : ℝ) (r) :=
  (T.move x y e b 0 t 0 r).op m

local notation "J₀" => {seam x y e}
local notation "N" => [time x]
local notation "qx" => Fabric.capGuard_one (X.F m) (time x) J₀

/-- Commutation of movement with an action after decoding. -/
def PassLaw (c t : ℝ) {d₁ d : Paint K} (pay : d₁ + r ≤ d)
    (qy : (X.F m).CapGuard (time y) N J₀)
    {z} (qz : (X.F m).CapGuard (time z) N J₀) : Prop :=
  ∀ u v w, (digit O t qy d₁).f v = (action g qz d₁ u).f ((digit O t qy d₁).f w) →
    (digit O c qx d).f (((pass T m x y e c t r).capMap N pay).f v) =
      (action g qz d u).f
        ((digit O c qx d).f (((pass T m x y e c t r).capMap N pay).f w))

omit [Fact p.Prime] in
lemma lamp_surj {N' J'} (bun : ((((D).lamp y J').op m).putL (((D).dim y J').op m)) =
     Fabric.Op.id _ _) (d) :
    Surjective (Γ (lampCap p T m y N' J' d)) := by
  have e := congrArg (fun f => f.capMap N' (add_zero d).le) bun
  dsimp only at e
  rw [capL, Fabric.Op.capMap_id] at e
  intro v
  refine ⟨(Γ ((((D).dim y J').op m).capDiag N' d)) v, Subtype.ext ?_⟩
  exact (congrArg (fun f => f.f v) e).trans (Fabric.capUp_self _ _ _ _ _)

open Fabric

local notation "forward" => pass T m x y e c 0 r
local notation "further" => pass T m x y e b t r
local notation "Z" => leg p c b
local notation "Y" => leg p 0 t
local notation "rz" => rise D m x c b J₀
local notation "ry" => rise D m y 0 t J₀

/--
Round trip through a reverse movement and then a further movement.
Decoding formulas are only needed for legs; movements themselves may
not be explicit, just commutation and Matches.
-/
lemma return_of_matches (pay : d₁ + r ≤ d) (h : d₂ ≤ d) (budget : d₂ + s ≤ d₁)
    (rev : ((T.patch x c 0).F m).Op ((T.patch y t 0).F m) J₀ s)
    (round : ((further).comp rev).Matches rz)
    (naturality : ((rz).putL forward).Matches ((further).putR ry))
    (ok : ((O.probe x c 0) m).OK) (okay : ((O.probe y 0 0) m).OK)
    (qy : (X.F m).CapGuard (time y) N J₀)
    (patch : ((T.patch y 0 0).F m).CapGuard (time y) N J₀)
    (lamp : Gleaming g O qy d₁)
    (surj : Surjective (Γ (lampCap p T m y N J₀ d₁)))
    (go : PassLaw g O c 0 pay qy qx) (more : PassLaw g O b t pay qy qy)
    (legX : LegCut g O c b qx d) (legY : LegCut g O 0 t qy d₁)
    (inj : Injective (action g qx d Z).f) :
    Return g O m x y e c pay h t where
  seen := qy.capSeen d
  comm u v := by
    apply Subtype.ext
    change (beam O m x y e c pay).f ((action g qx d₁ u).f v) =
      (action g qx d u).f ((beam O m x y e c pay).f v)
    rw [beam_eq, beam_eq]
    apply go
    obtain ⟨_, hl⟩ := lamp
    rw [hl, hl, action_comm]

  round v := by
    -- Decode v at cutoff c; reverse across the seam at larger cutoff t.
    obtain ⟨i, rfl⟩ := (dec_bij O m x c ok J₀ d₂).surjective v
    let j := (Γ (rev.capMap N budget)) i

    -- Feed the same coordinates as input via the lamp (cutoff 0).
    obtain ⟨k, hk⟩ := (decode_bij O m y 0 okay qy patch d₁).surjective
      (Γ (digit O t qy d₁) j)
    obtain ⟨w, rfl⟩ := surj k
    refine ⟨w, Subtype.ext ?_⟩

    let u := (lampCap p T m y N J₀ d₁).f w
    let f := ((forward).capMap N pay).f
    let f' := ((further).capMap N pay).f
    let vz := ((rz).capDiag N d).f
    let vy := ((ry).capDiag N d₁).f
    let i' := (((T.patch x c 0).F m).capUp N J₀ h).f i

    have square : vz (f u) = f' (vy u) := by
      have n := naturality.onCap N pay pay
      rw [capL, capR] at n
      exact congrArg (fun l => l.f u) n
    have trip : f' j = vz i' := by
      have n := (Op.capMap_comp N (further) rev budget pay).symm.trans
        (round.onCap N _ ((add_zero d₂).le.trans h))
      exact (congrArg (fun l => l.f i) n).trans
        (Op.capMap_pre N (rz) h (add_zero d).le i).symm
    have up :
        (digit O c qx d).f i' =
          ((X.F m).capUp N J₀ h).f ((digit O c qx d₂).f i) :=
      O.decode_to x c 0 m qx qx (Fabric.capUpTo _ _ _ h) (Fabric.capUpTo _ _ _ h) _ _

    -- On raising (and decoding) u gives Y*j; hence the same after f'.
    have through :
        (digit O b qx d).f (vz (f u)) =
          (action g qy d Y).f ((digit O b qx d).f (vz i')) := by
      rw [square, ← trip]
      apply more
      exact (legY u).trans (congrArg _ (congrArg Subtype.val hk))

    change (beam O m x y e c pay).f w =
      (action g qy d Y).f (((X.F m).capUp N J₀ h).f ((digit O c qx d₂).f i))
    rw [beam_eq, ← up]
    apply inj
    change (action g qx d Z).f ((digit O c qx d).f (f u)) = _
    rw [action_comm g qx qy, ← legX, ← legX]
    exact through

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday
