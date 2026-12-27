module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Ensemble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Words
import OAI.NumberTheory.BirchSwinnertonDyer.Tag

/-!
# From rosters to scores

A game adds financial data and clashing (death-zone) data to the
roster. Here we construct the corresponding score and its certificates
at dividing levels, given an objective at focus.

Objectives:
* At arch focus, prescribe column on live words, in Betti coordinates,
  on our piece. Then at each dividing level we can take the inverse
  Galois transform of the prescribed column as target on wire output.
* At finite focus, prescribe that the division points on live words
  are sufficiently small locally. Then a given Kummer column, acted on
  by the chosen sector representatives, will serve as wire target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open Common P2 _root_.Matrix Matrix

local notation "Ω" => AlgebraicClosure ℚ

section reductions

variable (C : Coeff) (p : Nat.Primes) (n : ℕ)

abbrev red {I : Type*} (x : I → ℤ) : I → ZMod (p.val ^ n) := fun i => x i

def rep {I : Type*} {p : Nat.Primes} {n : ℕ} (y : I → ZMod (p.val ^ n)) : I → ℤ :=
  fun i => (y i).val

lemma red_rep {I : Type*} (y : I → ZMod (p.val ^ n)) : red p n (rep y) = y := by
  funext i
  simp [red,rep]

lemma lc_actMod : IsLocallyConstant (actMod C p n) :=
  MatRep.clip_act_lc ⟨C.act p,C.continuous_act p⟩ _


lemma inv_actMod (g : GalAbs ℚ) (x) :
    actMod C p n g⁻¹ *ᵥ (actMod C p n g *ᵥ x) = x := by
  rw [actMod,actMod,mulVec_mulVec,← Matrix.map_mul,← map_mul,inv_mul_cancel,map_one]
  simp

lemma actMod_inv (g : GalAbs ℚ) (x) :
    actMod C p n g *ᵥ (actMod C p n g⁻¹ *ᵥ x) = x := by
  simpa only [inv_inv] using inv_actMod C p n g⁻¹ x

/-- Column prescribed as a Galois translate over the focus. -/
def cue {v : Place ℚ} {η : PlaceOver v → GalAbs ℚ} (hη : Continuous η)
    (x : C.ι → ZMod (p.val ^ n)) : Local v (C.ι → ZMod (p.val ^ n)) where
  toFun y := actMod C p n (η y) *ᵥ x
  isLocallyConstant := ((lc_actMod C p n).comp_continuous hη).comp (· *ᵥ x)

def archCue (e : C.ι → ℤ) :=
  cue C p n (η := fun y => (sector y).gal⁻¹)
    ((continuous_subtype_val.comp sector.continuous).inv) (red p n e)

end reductions

variable {Y : GS ℚ} {a : Shape} {M : OneMotive Y a}

lemma red_transform [Y.IsSemiAV] {p : Nat.Primes} {n : ℕ} {g : GalAbs ℚ} {x y}
    (h : M.Transform g (p.val ^ n) x y) :
    red p n y = actMod M.cof p n g *ᵥ red p n x := by
  funext i
  have he := (h.act_red p i).symm
  erw [RingHom.map_mulVec, show PadicInt.toZModPow n ∘ (fun j => (x j : ℤ_[p])) =
    red p n x from funext fun _ => map_intCast _ _] at he
  exact he

/-- Pull from sector to place coordinates. -/
def localize {I : Type*} (f : Sector I) : Local arch I where
  toFun x := f (sector x)
  isLocallyConstant := f.isLocallyConstant.comp_continuous sector.continuous

/-- Game data to present a score. `r` = round. `u` = arch start. -/
structure Game (M : OneMotive Y a) (v : Place ℚ) (s t u : ℝ) where
  A : Roster M
  r : Round
  seat : Seat v s t
  pre : ℝ
  pre_le : pre ≤ u
  funds : seat.Funds arch pre (A.price r)
  funds_focus : seat.Funds v seat.early (A.price r)
  clash : A.Clash r v seat.duration

namespace Game

variable {v : Place ℚ} {s t u : ℝ}
variable (G : Game M v s t u) (R : Realization) [R.World] (x : ℝ)

abbrev Word := G.A.Word G.r

variable [Y.IsSemiAV]

@[instance_reducible] def score : Score M.cof (R.sWire x) v s t u where
  seat := G.seat
  pre := G.pre
  pre_le := G.pre_le
  cost := G.A.price G.r
  nonneg := G.A.nonneg G.r
  funds := G.funds
  funds_focus := G.funds_focus
  Word := G.Word
  op := G.A.op G.r R x
  sum := G.A.sum_op ..
  admits := G.A.admits G.r R x
  dead := G.A.dead _ G.clash
  silent := G.A.silent _ _ _ G.clash
  color i := localize (G.A.color G.r i)

/-- Live on our piece at focus. -/
def Live (i : G.Word) (y : PlaceOver v) : Prop :=
  y ∈ G.seat.U ∧ y ∉ G.A.dead G.r G.clash i

variable {p : Nat.Primes} {n : ℕ} {Z : Pole}

/-- Financial requirements to provide a certificate at the dividing level. -/
structure Paid (Z : Pole) (m : ℕ+) : Prop where
  focus : High v s Z
  finish : High arch u Z
  high : High arch G.pre (Z + G.seat.F • Pole.atBase v)
  width : 0 ≤ Z.width
  le : G.A.price (G.r.lower m) ≤ Z + G.seat.F • Pole.atBase v - G.seat.P

section

variable (hd : p.val ^ n ∣ (G.r.n : ℕ))

def locate (i : G.Word) :=
  G.A.origin.vector (pp p n)
    (G.A.point (G.r.lower (pp p n)) (G.A.down G.r hd i))

lemma locate_color (i) (γ : ArchSector) :
    red p n (G.A.color G.r i γ) =
      actMod M.cof p n γ.gal *ᵥ red p n (G.locate hd i) :=
  red_transform (G.A.transform _ (m := pp p n) hd i γ)

/-- Certificate. The weights are canonical lifts (after forming a
vector depending only on coarse labels). No need to carry its exact
boundary when building the wire lift. -/
def certificate (hp : G.Paid Z (pp p n))
    (f : Local v (M.cof.ι → ZMod (p.val ^ n)))
    (h : ∀ i y, G.Live i y → red p n (G.locate hd i) = f y) :
    (G.score R x).Certificate Z p n (f.map rep) where
  focus := hp.focus
  finish := hp.finish
  high := hp.high
  width := hp.width
  weight i := rep (red p n (G.locate hd i))
  pays b :=
    (G.A.admits_down G.r R x (m := pp p n) hd fun j =>
      rep (red p n (G.A.origin.vector _ (G.A.point _ j))) b).mono hp.le
  live i y h₁ h₂ := congrArg rep (h i y ⟨h₁,h₂⟩)
  compat i y b := congrFun ((G.locate_color hd i (sector y)).trans
    (congrArg _ (red_rep p n _).symm)) b

end

section

/-- Arch objective: live words colored as the given coordinate vector. -/
structure Echo (G : Game M arch s t s) (e : M.shape → ℤ) : Prop where
  pre : G.pre = G.seat.early
  live (i y) : G.Live i y → G.A.color G.r i (sector y) = e

variable {G : Game M arch s t s} {e : M.shape → ℤ}

lemma Echo.reproduces (h : G.Echo e) : (G.score R x).Reproduces e :=
  ⟨h.pre,fun i y h₁ h₂ => h.live i y ⟨h₁,h₂⟩⟩

def Echo.cert (h : G.Echo e)
    (hd : p.val ^ n ∣ (G.r.n : ℕ)) (hp : G.Paid Z (pp p n)) :
    (G.score R x).Certificate Z p n ((archCue M.cof p n e).map rep) :=
  G.certificate R x hd hp _ (fun i y hl => by
    change _ = actMod M.cof p n (sector y).gal⁻¹ *ᵥ red p n e
    rw [← h.live i y hl,G.locate_color hd i,inv_actMod]
    rfl)

end

section

variable {K : Type} [Field K] [Algebra ℚ K]

def embed (e : Ω →ₐ[ℚ] K) (g : GalAbs ℚ) : Ω →ₐ[ℚ] K :=
  e.comp (g⁻¹).toAlgHom

/-- Finite objective: all live division points small locally. -/
structure Small (η : PlaceOver v → GalAbs ℚ) (e : Ω →ₐ[ℚ] K)
    (U : Set (Y.pts K)) (b : a → ℤ) : Prop where
  pre : G.pre = u
  m : G.A.m = 1
  boundary : G.A.h = b
  live (i y) : G.Live i y → Y.mapPts (embed e (η y)) (G.A.point G.r i) ∈ U

variable {G} {η : PlaceOver v → GalAbs ℚ} {e : Ω →ₐ[ℚ] K}
  {U : Set (Y.pts K)} {b : a → ℤ} {w : M.cof.ι → ZMod (p.val ^ n)}

lemma Small.locate (h : G.Small η e U b) (hn : (G.r.n : ℕ) = p.val ^ n)
    (i) :
    M.proj (G.locate hn.symm.dvd i) = b ∧
    M.endpoint (p.val ^ n) (G.locate hn.symm.dvd i) = G.A.point G.r i := by
  obtain ⟨h₁,h₂⟩ := G.A.origin.vector_spec ((G.A.tracks G.r i).down
    (m := pp p n) hn.symm.dvd).mul
  rw [Game.locate,Roster.point_down]
  refine ⟨h₁.trans h.boundary,h₂.trans ?_⟩
  have hd : (G.r.n : ℕ) / pp p n = 1 := by
    rw [show ((pp p n : ℕ+) : ℕ) = G.r.n from hn.symm,Nat.div_self G.r.n.pos]
  rw [hd,h.m,one_smul,one_smul]

def Small.cert (h : G.Small η e U b) (hη : Continuous η)
    (hn : (G.r.n : ℕ) = p.val ^ n) (hp : G.Paid Z (pp p n))
    (hs : TinySpec M e U b _ w) :
    (G.score R x).Certificate Z p n ((cue M.cof p n hη w).map rep) :=
  G.certificate R x hn.symm.dvd hp _ (fun i y hl => by
    change _ = actMod M.cof p n (η y) *ᵥ w
    obtain ⟨z,hz⟩ := M.exists_transform (η y)⁻¹ (pow_ne_zero n p.prop.ne_zero)
      (G.locate hn.symm.dvd i)
    obtain ⟨h₁,h₂⟩ := h.locate hn i
    have hu : Y.mapPts e (M.endpoint (p.val ^ n) z) ∈ U := by
      rw [hz.endpoint,h₂,GS.smul_pts,GS.mapPts_mapPts]
      exact h.live i y hl
    have he : red p n z = w := funext (hs z (hz.proj.trans h₁) hu)
    erw [← he, red_transform hz, actMod_inv]
    rfl)

end
end Game

/-- Festival of games over a partition. -/
structure Festival (M : OneMotive Y a) (v : Place ℚ) (s t u : ℝ) where
  I : Log.Shape
  game : I → Game M v s t u
  partition : Partition (fun i => (game i).seat.U)

namespace Festival

open P3 _root_.CategoryTheory CategoryTheory

variable {v : Place ℚ} {s t u : ℝ} [Y.IsSemiAV]
variable (F : Festival M v s t u) (R : Realization) [R.World] (x : ℝ)

@[instance_reducible] def ensemble : Ensemble M.cof (R.sWire x) v s t u where
  I := F.I
  score i := (F.game i).score R x
  partition := F.partition

def stream : Stream M.cof (R.sWire x) ((Pane.band v s t).obj (R.sWire x)) u :=
  (F.ensemble R x).signal (R.binary_sWire x)

variable {p : Nat.Primes} {n : ℕ} {Z : Pole}

section

variable {F : Festival M arch s t s} {e : M.shape → ℤ}

def Echo (F : Festival M arch s t s) (e : M.shape → ℤ) : Prop :=
  ∀ i, (F.game i).Echo e

lemma Echo.reproduces (h : F.Echo e) : (F.ensemble R x).Reproduces e :=
  fun i => (h i).reproduces R x

lemma Echo.entry (h : F.Echo e) (b) :
    (F.stream R x).entry b t = e b • 𝟙 _ :=
  (h.reproduces R x).prefix_entry _ b

lemma Echo.lift (h : F.Echo e)
    (hd : ∀ i, p.val ^ n ∣ ((F.game i).r.n : ℕ))
    (hp : ∀ i, (F.game i).Paid Z (pp p n)) :
    ∃ wire, (F.stream R x).Lift Z p n wire :=
  (h.reproduces R x).lift (R.binary_sWire x) (fun i => (h i).cert R x (hd i) (hp i))

end

variable {K : Type} [Field K] [Algebra ℚ K] {q : Nat.Primes}

lemma feeds {F : Festival M (.finite q) 0 t u} {η : PlaceOver (.finite q) → GalAbs ℚ}
    {e : Ω →ₐ[ℚ] K} {U : Set (Y.pts K)} {b : a → ℤ}
    (h : ∀ i, (F.game i).Small η e U b) (hη : Continuous η)
    (hn : ∀ i, ((F.game i).r.n : ℕ) = p.val ^ n)
    (hp : ∀ i, (F.game i).Paid Z (pp p n))
    {w : M.cof.ι → ZMod (p.val ^ n)} (hs : TinySpec M e U b _ w) :
    (F.stream R x).Feeds Z η p n w :=
  (F.ensemble R x).feeds (R.binary_sWire x)
    (fun i => (h i).cert R x hη (hn i) (hp i) hs)
    (fun i => (h i).pre)
    (fun y => congrFun (red_rep p n (cue M.cof p n hη w y)))

end Festival
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
