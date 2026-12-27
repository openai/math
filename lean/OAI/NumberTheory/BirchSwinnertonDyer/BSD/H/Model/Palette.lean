module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.CC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.ModelWash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open CAT H2 Ink P2 Count _root_.Filter Filter

variable {σ : Scale} {F : Level} {G : Rig} {T : Set ℝ}

/-- Realizing the lengths and shears of local digit profiles. -/
structure Sketch (U : Burner (places F) G σ T) (v : FPlace F) where
  mark {D : CountCat σ} (f : Trace v.p D) : U.st (some v) (tag D)
  centered {D : CountCat σ} (f : Trace v.p D) : Centered (mark f)
  full {D : CountCat σ} (h : ∀ n, Dies v.p (D n)) {t : ℝ} (ht : 0 ≤ t) :
    mark (Trace.full h t) = U.c (some v) t (tag D)
  dist_mark {D : CountCat σ} (f g : Trace v.p D) : dist (mark f) (mark g) ^ 2 = f.energy g
  emits {D E : CountCat σ} (f : Trace v.p D) (g : Trace v.p E) (e : ∀ n, D n →+ E n)
    (h : ∀ᶠ n in σ.f, ∀ r ∈ belt v.p,
      f.ker n r ≤ (g.ker n r).comap (Bits.map v.p (e n))) :
    U.emits (mark f) (asTag D E fun n => e n) (mark g)

/-- A box request: smaller-field tape allows lower-dimensional pricing. -/
structure Request (σ : Scale) (F : Level) where
  s : Shade F
  B : FreqBox
  c : Coords σ
  bound : ℝ
  generators : Generators s.K bound

namespace Request

variable (r : Request σ F)

abbrev reel (M : Radix σ) := spool r.s.K r.c M

/-- Expected codimension. -/
def rank := r.c.volume * r.B.μ

def price (t : Tariff) (w : ℝ) := t.price r.s r.bound r.B r.c.volume w

/-- Branch box masked by frequency. -/
abbrev wash (v : FPlace F) := Wash.basic (r.s.branch v)

abbrev margin (v : FPlace F) := Wash.high v.p r.B

abbrev pad (v : FPlace F) (h : ℝ) := digits r.s.K r.c v.p (r.margin v h)

def mask (v : FPlace F) (h : ℝ) : Trace v.p (r.pad v h) :=
  (r.wash v).sketch r.B r.c (r.margin v h) h

def readTag (v : FPlace F) (M : Radix σ) (h : ℝ) : Label.Map (tag (r.reel M)) (tag (r.pad v h)) :=
  asTag _ _ fun n z =>
    pack _ _ (pRadix σ v.p (r.margin v h)) n (unpack _ _ M n z)

end Request

structure Palette (U : Burner (places F) G σ T) (S : Set (FPlace F)) where
  sketch (v : FPlace F) (hv : v ∈ S) : Sketch U v

variable {U : Burner (places F) G σ T} {S : Set (FPlace F)}

/-- Two shear tests witnessing containment of a prospective box predicate
in a local evaluation kernel. -/
def Sketch.Writes {v : FPlace F} (s : Sketch U v)
    (r : Request σ F) (M : Radix σ) (h : ℝ)
    (z : U.st (some v) (tag (r.reel M))) : Prop :=
  U.emits z (fun _ => id) (U.c (some v) 0 (tag (r.reel M))) ∧
  U.emits z (r.readTag v M h) (s.mark (r.mask v h))

namespace Palette

/-- A generic state whose specializations write. -/
structure Runner (P : Palette U S) (t : Tariff)
    (r : Request σ F) (M : Radix σ)
    (x : U.st none (tag (r.reel M))) : Prop where
  centered : Centered x
  norm : dist 0 x ^ 2 ≤ r.rank
  height : U.h x ≤ (r.price t M.width : ℝ)
  writes (v) (hv : v ∈ S) (h : ℝ) (hp : 0 < h) :
    (P.sketch v hv).Writes r M h (U.R v (scale h x))

/-- Finite data box supply. -/
def Broad (P : Palette U S) (t : Tariff) : Prop :=
  ∀ (r : Request σ F) (w : ℝ), ∃ M : Radix σ, w ≤ M.width ∧ ∃ x, P.Runner t r M x

end Palette

/-- The finite data obligation. -/
def FD (t : Tariff) (σ : Scale) (F : Level) (S : Set (FPlace F))
    (o : Ornament (places F)) : Prop :=
  ∃ G : Rig, ∃ U : PRE (places F) G σ,
    o.On U.toHSystem ∧ ∃ P : Palette U S, P.Broad t

namespace Sketch

variable {v : FPlace F} (s : Sketch U v) {D : CountCat σ} (f g : Trace v.p D)

lemma norm : dist 0 (s.mark f) ^ 2 = (Trace.full f.dies 0).energy f := by
  rw [← s.dist_mark, s.full _ le_rfl, U.c_zero]

variable {f g} in
lemma mark_eq (h : f.Matches g) : s.mark f = s.mark g := by
  simpa [h.energy_zero] using s.dist_mark f g

lemma dist_shift {t} (ht : 0 ≤ t) :
    dist (s.mark (f.shift t)) (s.mark (g.shift t)) = dist (s.mark f) (s.mark g) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [s.dist_mark,s.dist_mark,f.energy_shift_both g ht]

lemma ray : CAT.Ray (fun t => s.mark (f.shift t)) √(tag D).rate := by
  intro x y hx hy
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [s.dist_mark,f.energy_shift _ hx,f.energy_comm,f.energy_shift _ hy,
    ← s.dist_mark,dist_self,f.cost_shift hy,rate_tag,mul_pow,
    sq_abs,Real.sq_sqrt ENNReal.toReal_nonneg]
  ring

lemma mark_shift {t} (ht : 0 ≤ t) :
    s.mark (f.shift t) = (U.hot (some v) _).flow (s.mark f) t := by
  let D' := U.hot (some v) (tag D)
  refine (s.ray f).unique (C := dist (s.mark f) 0 + dist 0 (s.mark f))
    (D'.ray (s.mark f)) ?_ ?_ ht
  · rw [Direction.flow_zero,s.mark_eq f.shift_zero]
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  apply (dist_triangle _ (D'.flow 0 z) _).trans
  refine add_le_add ?_ (D'.short ..)
  have hm : (Trace.full f.dies z).Matches ((Trace.full f.dies 0).shift z) :=
    Eventually.of_forall fun _ _ hr => by
      simp [Trace.ker_full _ _ _ hr,Trace.ker_shift _ _ _ hr,slide_zero]
  rw [show D'.flow 0 z = _ from U.hot_flow _ hz _,← s.full f.dies hz,
      s.mark_eq hm,s.dist_shift _ _ hz,s.full _ le_rfl,U.c_zero]

lemma hot_dist {t} (ht : 0 ≤ t) :
    dist ((U.hot (some v) _).flow (s.mark f) t) ((U.hot (some v) _).flow (s.mark g) t) =
      dist (s.mark f) (s.mark g) := by
  rw [← s.mark_shift _ ht,← s.mark_shift _ ht,s.dist_shift _ _ ht]

variable {f g} in
lemma emits_id (h : f.Forces g) : U.emits (s.mark f) (fun _ => id) (s.mark g) := by
  have e := s.emits f g (fun _ => AddMonoidHom.id _)
    (h.mono fun n hn r hr => by simpa using hn r hr)
  convert e using 1
  funext n x
  exact ((enc D n).apply_symm_apply x).symm

lemma emits_self : U.emits (s.mark f) (fun _ => id) (s.mark f) :=
  s.emits_id (Trace.Matches.refl f).forces

lemma emits_zero : U.emits (s.mark f) (fun _ => id) (U.c (some v) 0 (tag D)) := by
  rw [← s.full f.dies le_rfl]
  exact s.emits_id <| Eventually.of_forall fun _ _ hr => by
    simp [Trace.ker_full _ _ _ hr,slide_zero]

end Sketch

namespace Sketch

variable {A : Anchored (places F) G σ} {v : FPlace F}
  (s : Sketch A.toBurner v) {D : CountCat σ} (f : Trace v.p D)

lemma mark_shift_spin {t} (ht : 0 ≤ t) :
    s.mark (f.shift t) = (A.spin (some v) _).shift t (s.mark f) := by
  rw [s.mark_shift _ ht,A.hot_eq_spin _ _ _ ht]

lemma coord : (A.spin (some v) _).coord 0 (s.mark f) = f.cost := by
  have e := (A.spin (some v) _).dist_shift_sq 0 (s.mark f) 1
  rw [← s.mark_shift_spin _ zero_le_one,s.norm,s.norm, Trace.energy_comm,Trace.energy_shift _ _ zero_le_one,
    f.energy_comm,Trace.cost_full _ le_rfl,A.spin_speed,rate_tag,Real.sq_sqrt ENNReal.toReal_nonneg] at e
  linarith

end Sketch

namespace Request
variable (r : Request σ F)

lemma rank_nonneg : 0 ≤ r.rank := mul_nonneg r.c.volume_nonneg r.B.μ_pos.le

lemma price_nonneg (t : Tariff) {w} (h : 0 ≤ w) : 0 ≤ r.price t w :=
  mul_nonneg (mul_nonneg r.c.volume_nonneg r.B.ν_pos.le)
    (add_nonneg h (mul_nonneg r.B.pos.le (t.error_pos r.B r.generators).le))

lemma readTag_rep (v : FPlace F) (M : Radix σ) (h : ℝ) :
    Lab.Rep ((CC σ).map (digit _ _ M _ _ : r.reel M ⟶ r.pad v h)) (r.readTag v M h) :=
  CC_rep (digit_rep ..)

end Request

namespace Sketch

variable {A : Anchored (places F) G σ} {v : FPlace F} (s : Sketch A.toBurner v)

def Selected (Q : Bouquet A) : Prop :=
  ∀ {D : CountCat σ} (f : Trace v.p D), s.mark f ∈ Q.set (some v) (tag D)

end Sketch

namespace Palette

def shrink (P : Palette U S) (S' : Set (FPlace F)) (h : S' ⊆ S) : Palette U S' :=
  ⟨fun v hv => P.sketch v (h hv)⟩

lemma Runner.finite {P : Palette U S} {t r M x} (h : P.Runner t r M x) :
    U.h x < ⊤ :=
  h.height.trans_lt (WithTop.coe_lt_top _)

/-- All widths paying for the 2-adic box. -/
def Complete (P : Palette U S) (t : Tariff) : Prop :=
  ∀ (r : Request σ F) (M : Radix σ), r.B.h * Real.log 2 ≤ M.width → ∃ x, P.Runner t r M x

variable {A : Anchored (places F) G σ}

def Selected (P : Palette A.toBurner S) (Q : Bouquet A) : Prop :=
  ∀ v hv, (P.sketch v hv).Selected Q

def Finished (P : Palette A.toBurner S) (t : Tariff) (Q : Bouquet A) : Prop :=
  P.Selected Q ∧ ∀ (r : Request σ F) (M : Radix σ), r.B.h * Real.log 2 ≤ M.width →
    ∃ x ∈ Q.set none (tag (r.reel M)), P.Runner t r M x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Palette
