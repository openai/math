module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelAligned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Long compositions of global operations

If operation matrices satisfy path-composition identities and short
steps lift jointly, composition along polynomial-length paths lifts.

We also give some helper notation for zero-fee operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {I α : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}

namespace WOp

/-- Sensor single-key zero fee. -/
structure Fair {x y : Wrd I} (f : WOp x y) (k : WKey I) : Prop where
  single : f.Single k
  avail : f.Avail
  cost : f.cost ≤ 0

namespace Fair

variable {x y z : Wrd I} {f g : WOp x y} {h : WOp y z} {k : WKey I}

lemma right (hf : f.Fair k) (w : Wrd I) : (f.right w).Fair k :=
  ⟨hf.single.right _, hf.avail.right _, by simpa using hf.cost⟩

lemma comp (hf : f.Fair k) (hh : h.Fair k) : (f.comp h).Fair k :=
  ⟨hf.single.comp hh.single, hf.avail.comp hh.avail, by simpa using add_le_add hf.cost hh.cost⟩

variable {p : Nat.Primes}

lemma fee (hf : f.Fair k) : STw.ofTT p f.cost ≤ 0 := map_nonpos _ hf.cost

variable [Finite I] [LinearOrder I] (S : Sense R p I) (ps : List (Cut (STw p I)))

/-- Application at equal twists. -/
def app (hf : f.Fair k) (t : STw p I) :
    (Γ (S.slot x ps)).obj t ⟶ (Γ (S.slot y ps)).obj t :=
  (f.eval S ps).Γ.app t t (add_le_of_nonpos_right hf.fee)

lemma app_comp (hf : f.Fair k) (hh : h.Fair k) (t) :
    (hf.comp hh).app S ps t = hf.app S ps t ≫ hh.app S ps t := by
  unfold app
  rw [eval_comp, Sat.Γ_relax, Sat.Γ_comp, Sat.relax_app]
  exact Sat.comp_app ..

lemma app_eq (hf : f.Fair k) (hg : g.Fair k) (hk : k.WFAt p)
    (he : ∀ l, k.Labels l → f.mat p l = g.mat p l) (t) :
    hf.app S (k.scuts p) t = hg.app S (k.scuts p) t :=
  congrArg (fun q => q.Γ.app t t (add_zero t).le)
    (hf.single.eval_eq hg.single hk (hf.avail.ready S) (hg.avail.ready S)
      hf.fee hg.fee (fun l hl => by rw [testMat, he l hl]; rfl))

end Fair
end WOp

variable [Finite I] [LinearOrder I]

section
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R B D}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}

/-- Sensor shelf for a bare word. -/
abbrev Bare (R : Realization) [R.World] (B : α → AxBlock ℝ I) (D : Dial b I T)
    (x : α → Wrd I) (t : T) :=
  Scan.shelf D (fun s : Sonde R b B => s.sense.X (x s.i)) t

variable (hf : ∀ i, (f i).Fair .glob)

def Bare.move (R : Realization) [R.World] (B : α → AxBlock ℝ I) (D : Dial b I T)
    (t : T) : Bare R B D x t ⟶ Bare R B D y t :=
  fun s => (hf s.i).app s.sense [] _

lemma Station.Has.lift_move (h : S.Has [] 0 f) (t : T) :
    ((S.scan h.src.valid).rig t).Lift ((S.scan h.tgt.valid).rig t)
      (Bare.move hf R B D t) :=
  h.lift_app t t (add_zero t).le

lemma Station.has_move (hx : S.Valid x) (hy : S.Valid y)
    (h : ∀ᶠ t in D.rays.high, ((S.scan hx).rig t).Lift ((S.scan hy).rig t)
      (Bare.move hf R B D t)) :
    S.Has [] 0 f := by
  apply Station.has_high (S.slotNil hx) (S.slotNil hy) (fun i => by simpa using (hf i).cost)
    (fun s => (hf _).single.admits ((hf _).avail.ready s.sense))
  filter_upwards [h] with t ht
  exact (show ∀ c, c = t → ∀ h,
    ((S.slotNil hx).rig t).Lift ((S.slotNil hy).rig c)
      ((Station.evalArrow (D := D) R B [] (f := f) (d := 0)
        (fun i => by simpa using (hf i).cost)).app t c h)
    from by rintro _ rfl _; exact ht) _ (add_zero t) le_rfl

end

namespace Model
open Rail Route Filter

variable {β : Type} {b' : Budget β}
variable {M : Model R}

/-- Bare wire rig at each twist. -/
abbrev wire {x : α → Wrd I} (hx : M.Valid b B x) (t : OTb b I) :
    Rig (saw ..) (Bare R B (.ord b I) x t) := (M.scan hx).rig t

lemma wire_pull {x} (hx : M.Valid b B x) (r : β → α) (le : (b.comp r).LinLe b') (t) :
    ((wire hx t).pull r le.le).LIso
      (wire (hx.reindex r le) (Twist.reindexMap r le.lin t)) (.refl _) :=
  have h : (M.scan hx).Pulls r le (M.scan (hx.reindex r le)) :=
    ⟨_, M.reindex_test hx r le⟩
  h.lIso t

variable {n : α → ℕ} {x : α → Wrd I} {y : Node n → Wrd I}
variable {f : ∀ q : Node n, WOp (x q.1) (y q)}
    {d : ∀ e : Edge n, WOp (y (prev e)) (y (post e))}

lemma has_path (hn : Bound.Poly b.v (fun i => n i))
    (hx : M.Valid b B x)
    (hy : M.Valid (nb b n) (fun q => B q.1) y)
    (hf : ∀ q, (f q).Fair .glob)
    (hd : ∀ e, (d e).Fair .glob)
    (base : (M.station b B).Has [] 0 (fun i => f (head n i)))
    (step : (M.station (eb b n) (fun e => B e.1)).Has [] 0 d)
    (he : ∀ e p l, (f (post e)).mat p l = (d e).mat p l * (f (prev e)).mat p l) :
    (M.station b B).Has [] 0 (fun i => f (tail n i)) := by
  apply Station.has_move (fun i => hf _) hx (hy.comp (tail n))
  let N : Node n → α := Sigma.fst
  let E : Edge n → α := Sigma.fst
  let nt : OTb b I → OTb (nb b n) I := Twist.reindexMap N (.refl _)
  let et : OTb b I → OTb (eb b n) I := Twist.reindexMap E (.refl _)
  have high : Tendsto nt (Dial.ord b I).rays.high (Dial.ord (nb b n) I).rays.high :=
    (Twist.reindexMap_aligned N (.refl _) (.refl _)).high
  filter_upwards [(M.scan hx).represented_high,
    high.eventually (M.scan hy).represented_high] with t ux vy
  let v := wire hy (nt t)
  let u := wire hx t
  let Y := Bare R (fun q => B q.1) (.ord _ I) y (nt t)
  let g : (constN n).obj (Bare R B (.ord _ I) x t) ⟶ Y :=
    Bare.move hf R (fun q => B q.1) (.ord _ I) (nt t)
  let j : earlier.obj Y ⟶ Route.step.obj Y :=
    Bare.move hd R (fun e => B e.1) (.ord _ I) (et t)
  have hb : u.Lift v.startN (begin.map g) :=
    (base.lift_move (fun i => hf _) t).replace u.lIso_refl
      (wire_pull hy (head n) (.refl b) (nt t)).symm
  have hj : v.preN.Lift v.stepN j :=
    (step.lift_move hd (et t)).replace
      (wire_pull hy prev (.refl (eb b n)) (nt t)).symm
      (wire_pull hy post (.refl (eb b n)) (nt t)).symm
  have eq : Route.step.map g = earlier.map g ≫ j := by
    funext s
    let a := s.tw (.ord (eb b n) I) (et t)
    have h := (hf (post s.i)).app_eq s.sense ((hf (prev s.i)).comp (hd s.i)) (by simp)
      (fun l _ => by rw [WOp.mat_comp, he]) a
    exact h.trans ((hf (prev s.i)).app_comp s.sense [] (hd s.i) a)
  have lifted : (u.pathConst n).Lift v g := Rig.lift_path hn vy ux hb hj eq
  exact lifted.endN_of_pathConst_left.replace u.lIso_refl (wire_pull hy (tail n) (.refl b) _)

lemma works_path (hn : Bound.Poly b.v (fun i => n i))
    (hy : M.Valid (nb b n) (fun q => B q.1) y)
    (hf : ∀ q, (f q).Fair .glob)
    (base : (M.station b B).Works .glob 0 (fun i => f (head n i)))
    (step : (M.station (eb b n) (fun e => B e.1)).Works .glob 0 d)
    (he : ∀ e p l, (f (post e)).mat p l = (d e).mat p l * (f (prev e)).mat p l) :
    (M.station b B).Works .glob 0 (fun i => f (tail n i)) := by
  have hx : M.Valid b B x := base.src
  refine .mk' base.wf hx (hy.comp (tail n)) (fun i => (hf _).single)
    (fun i => (hf _).avail) ?_
  have hd (e) : (d e).Fair .glob :=
    ⟨step.single e, step.avail e, by simpa only [map_zero] using step.cost e⟩
  intro w hw
  change M.Valid b B w at hw
  refine has_path hn (hx.mul hw) (hy.mul (hw.comp Sigma.fst))
    (fun q => (hf q).right _) (fun e => (hd e).right _)
    (base.has_right hw) (step.has_right (hw.comp Sigma.fst)) ?_
  intro e p l
  rw [WOp.mat_right, WOp.mat_right, WOp.mat_right, he, ← Matrix.mul_kronecker_mul, one_mul]

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
