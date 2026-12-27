module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Triangular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Resonance.Resonance
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Sum-shift algebra and frequency theorem

Adding an object acts as a shift on vertical homology. The theorem `frequency`
gives a recurrence for the classes obtained by adding successive copies of a
functor.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E] {d : ℤ}

/-- Effect of a stem of functors on vertical homology. -/
def echo : Stem (C ⥤ D) → (V C d →ₗ[ℚ] V D d) :=
  Stem.lift run fun _ _ => run_iso

@[simp] theorem echo_bud (F : C ⥤ D) : echo (d := d) (bud F) = run F := rfl

variable [Preadditive D] [Ship D]

theorem echo_pre (F : C ⥤ E) (t : Stem (E ⥤ D)) (x : V C d) :
    echo t (run F x) = echo (prePlant F t) x := by
  induction t using Stem.ind
  exact run_run ..

theorem echo_post [Preadditive E] [Ship E] (F : D ⥤ E) [F.Additive]
    (t : Stem (C ⥤ D)) (x : V C d) :
    run F (echo t x) = echo (postPlant F t) x := by
  induction t using Stem.ind
  exact run_run ..

def tune (s : Stem D) : Stem (D ⥤ D) :=
  bud (𝟭 D) + patchPlant D s

theorem echo_tune (s : Stem D) (t : Stem (C ⥤ D)) (x : V C d) :
    echo (tune s) (echo t x) = echo (t + patchPlant C s) x := by
  induction t using Stem.ind
  rw [echo_bud, echo_pre, tune, map_add]
  induction s using Stem.ind; rfl


def tuneHom : Multiplicative (Stem D) →* Module.End ℚ (V D d) where
  toFun s := echo (tune s.toAdd)
  map_one' := by
    apply LinearMap.ext; intro x
    simp [tune]
  map_mul' s t := by
    apply LinearMap.ext; intro x
    rw [Module.End.mul_apply, echo_tune]
    rw [tune, tune, show (s*t).toAdd = s.toAdd+t.toAdd from rfl, map_add, ← add_assoc, add_right_comm]

abbrev Pitch (D : Type 1) [Category.{0} D] := AddMonoidAlgebra ℚ (Stem D)


def note (s : Stem D) : Pitch D := AddMonoidAlgebra.of _ _ (.ofAdd s)

@[elab_as_elim] theorem pitch_ind {motive : Pitch D → Prop} (x)
    (obj : ∀ X : D, motive (note (bud X)))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (c : ℚ) x, motive x → motive (c • x)) : motive x := by
  refine AddMonoidAlgebra.induction_on x ?_ add smul
  intro s; induction s using Stem.ind; exact obj _

def volume : Pitch D →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift _ _ _ 1

@[simp] theorem volume_note (s : Stem D) : volume (note s) = 1 := by simp [volume,note]

/-- Module structure: note plays via tune, i.e. adding that object. -/
scoped instance : Module (Pitch D) (V D d) :=
  Module.compHom _ (AddMonoidAlgebra.lift _ _ _ (tuneHom (D := D) (d := d))).toRingHom

theorem note_smul (s : Stem D) (x : V D d) : note s • x = echo (tune s) x := by
  change AddMonoidAlgebra.lift _ _ _ tuneHom (note s) x = _
  simp [note]; rfl

theorem note_echo (s : Stem D) (t : Stem (C ⥤ D)) (x : V C d) :
    note s • echo t x = echo (t + patchPlant C s) x :=
  (note_smul ..).trans (echo_tune ..)

def octave [Preadditive E] [Ship E] (F : D ⥤ E) [F.Additive] :
    Pitch D →ₐ[ℚ] Pitch E :=
  AddMonoidAlgebra.mapDomainAlgHom _ _ (plant F)

@[simp] theorem octave_note [Preadditive E] [Ship E] (F : D ⥤ E) [F.Additive]
    (s : Stem D) : octave F (note s) = note (plant F s) := by
  change AddMonoidAlgebra.mapDomain _ (.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

def tune_obj (Y : D) : D ⥤ D := mate (𝟭 D) ((Functor.const D).obj Y)

theorem note_obj (Y : D) (x : V D d) : note (bud Y) • x = run (tune_obj Y) x :=
  note_smul ..

theorem volume_smul (s : Pitch D) (x : V D d) :
    V.aug (s • x) = volume s * V.aug x := by
  induction s using pitch_ind with
  | obj => rw [note_obj]; simp
  | add s t h g => rw [add_smul, map_add, map_add, h,g,add_mul]
  | smul c s h => rw [smul_assoc, map_smul, h, map_smul, smul_mul_assoc]

theorem run_smul [Preadditive E] [Ship E] (F : D ⥤ E) [F.Additive]
    (s : Pitch D) (x : V D d) :
    run F (s • x) = octave F s • run F x := by
  induction s using pitch_ind with
  | obj Y =>
    rw [note_smul, octave_note, echo_post, tune, map_add,
      ← echo_bud F, note_echo, post_bud, patch_bud, post_bud, const_post]
    rfl
  | add s t h g => simp [add_smul, h, g]
  | smul c s h => rw [smul_assoc,map_smul,h,map_smul,smul_assoc]

omit [Preadditive D] [Ship D] in
def route (F : C × D ⥤ E) : Pitch D →ₗ[ℚ] V C d →ₗ[ℚ] V E d :=
  let f := (Functor.curry.obj F).flip
  (Free.lift (Stem.lift (fun Y => run (f.obj Y))
    (fun _ _ e => run_iso (f.mapIso e)))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem route_note (F : C × D ⥤ E) (Y) :
    route (d := d) F (note (bud Y)) = run (Prod.sectL C Y ⋙ F) := by
  unfold route
  rw [LinearMap.comp_apply]
  exact Free.lift_dot ..

/-! ### Frequency via toggling -/

variable {X : C} {n : ℕ}

def Fits (f : Finset (Fin n) → Stem (Table X ⥤ D)) : Prop :=
  ∃ p : Patch X n D, ∀ t, bud (p.showAt t) = f t

namespace Fits

variable {f g : Finset (Fin n) → Stem (Table X ⥤ D)}

open CategoryTheory.Prod

theorem add (hf : Fits f) (hg : Fits g) : Fits (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf; obtain ⟨q,hq⟩ := hg
  let J := (parcel D).join
  refine ⟨{
    Y := J.obj (p.Y,q.Y)
    go := fun s v w => J.map (p.go s v w ×ₘ q.go s v w)
    refl := fun _ _ => by rw [p.refl,q.refl]; exact J.map_id _
    comp := fun _ _ _ _ => by
      rw [← J.map_comp]
      exact congrArg _ (Prod.ext (p.comp ..) (q.comp ..))
    stable := fun _ _ _ _ => by rw [p.stable,q.stable]
    skip := fun _ _ _ _ h => by rw [p.skip _ _ _ _ h,q.skip _ _ _ _ h]
  }, fun t => ?_⟩
  change _ = f t + g t
  rw [← hp, ← hq]
  rfl

omit [Preadditive D] [Ship D] in
theorem base [NeZero n] (k : Stem (Table X ⥤ D)) :
    Fits (fun _ : Finset (Fin n) => k) := by
  induction k using Stem.ind
  rename_i F
  refine ⟨{
    Y := F.obj (chair X)
    go := fun _ v w => F.map (gap (v.atI 0) (w.atI 0))
    refl := fun _ _ => by rw [gap_self,F.map_id]
    comp := fun _ _ _ _ => by rw [← F.map_comp,gap_span]
    stable := fun t g v w => congrArg F.map (gap_pre g _ _)
    skip := fun _ _ _ _ _ => rfl
  }, fun t => ?_⟩
  apply congrArg bud
  refine Functor.hext (fun _ => rfl) (fun _ _ g => heq_of_eq ?_)
  change F.map (gap (𝟙 _) g) = _
  simp [gap]

omit [Preadditive D] [Ship D] in
theorem toggle (F : Table X ⥤ D) (i : Fin n) :
    Fits (fun t => if i ∈ t then bud ((Functor.const (Table X)).obj (F.obj (chair X)))
                         else bud F) := by
  refine ⟨{
    Y := F.obj (chair X)
    go := fun t v w => if i ∈ t then 𝟙 _ else F.map (gap (v.atI i) (w.atI i))
    refl := fun _ _ => by simp
    comp := fun _ _ _ _ => by split; simp; rw [← F.map_comp,gap_span]
    stable := fun t g v w => by split; rfl; exact congrArg F.map (gap_pre g _ _)
    skip := fun t j v w h => by
      by_cases e : i = j
      · subst j; simp [h]
      · simp [e]
  }, fun t => ?_⟩
  dsimp only
  split
  · rename_i hi
    apply congrArg bud
    refine Functor.hext (fun _ => rfl) (fun _ _ g => heq_of_eq ?_)
    exact _root_.ite_eq_left hi
  · rename_i hi
    apply congrArg bud
    refine Functor.hext (fun _ => rfl) (fun _ _ g => heq_of_eq ?_)
    change (if i ∈ t then 𝟙 _ else F.map (gap (𝟙 _) g)) = _
    simp [hi,gap]

omit [Preadditive D] [Ship D] in
theorem check (hf : Fits f) (hd : d < n) (x : V (Table X) d) :
    ∑ t, sgn t.card • echo (f t) x = 0 := by
  obtain ⟨p,hp⟩ := hf
  simpa only [← hp, echo_bud] using p.check hd x

end Fits

variable (F : Table X ⥤ D)

def hit : Stem D := bud (F.obj (chair X))

def toggle (i : Fin n) (t : Finset (Fin n)) :=
  if i ∈ t then patchPlant (Table X) (hit F) else bud F

def keys (s t : Finset (Fin n)) := ∑ i ∈ s, toggle F i t

theorem fits_keys [NeZero n] (s : Finset (Fin n)) : Fits (keys F s) := by
  induction s using Finset.induction_on with
  | empty => unfold keys; simp only [Finset.sum_empty]; exact Fits.base _
  | @insert i s hi ih =>
    have h : keys F (insert i s) = fun t => toggle F i t + keys F s t :=
      funext fun _ => Finset.sum_insert hi
    rw [h]
    exact Fits.add (Fits.toggle F i) ih

theorem keys_before {s t} {i : Fin n} (hi : i ∉ s) (ht : t ⊆ s) :
    keys F (insert i s) t = bud F + keys F s t := by
  rw [keys, Finset.sum_insert hi, toggle, _root_.ite_eq_right (fun h => hi (ht h))]
  rfl

theorem keys_after {s} {i : Fin n} (hi : i ∉ s) (t) :
    keys F (insert i s) (insert i t) = keys F s t + patchPlant _ (hit F) := by
  rw [keys, Finset.sum_insert hi, toggle, _root_.ite_eq_left (Finset.mem_insert_self ..), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have : j ≠ i := by rintro rfl; contradiction
  simp [toggle, this]

open Resonance

variable (f : Steps → Stem (Table X ⥤ D)) (x : V (Table X) d)

def wave (f : Steps → Stem (C ⥤ D)) (x : V C d) : Steps → V D d :=
  fun p => echo (f p) x

def pitchPoly : Polynomial (Pitch D) :=
  Polynomial.X - Polynomial.C (note (hit F) - 1)

theorem pitchBeat (a) (w : Steps → V D d) (p) :
    beat a (pitchPoly F) w p = w (p+a) - note (hit F) • w p := by
  simp [pitchPoly, beat, diffo, fwdDiff]

theorem bins (a) (hf : ∀ p, f (p+a) = f p + bud F)
    (s : Finset (Fin n)) (p) :
    beat a (pitchPoly F ^ s.card) (wave f x) p =
    ∑ t ∈ s.powerset, sgn t.card • echo (f p + keys F s t) x := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp [keys,wave]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ', map_mul, Module.End.mul_apply,
      pitchBeat, ih, ih, Finset.sum_powerset_insert hi, Finset.smul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht := Finset.mem_powerset.mp ht
    rw [keys_before F hi ht, keys_after F hi,
      Finset.card_insert_of_notMem (fun h => hi (ht h)), hf, sgn_succ,
      smul_comm (note _), note_echo, add_assoc, add_assoc, neg_smul, sub_eq_add_neg]

theorem frequency (a) (s : Stem (Table X ⥤ D)) (hf : ∀ p, f (p+a) = f p + s) :
    ∃ P, Fade (R := Pitch D) volume P ∧ beat a P (wave f x) = 0 := by
  induction s using Stem.ind
  rename_i F
  let t := Finset.univ (α := Fin (d.toNat+1))
  refine ⟨pitchPoly F ^ t.card, Fade.pow (Fade.factor _ (by simp)) _, ?_⟩
  funext p
  rw [bins F f x a hf t, show t.powerset = Finset.univ from Finset.powerset_univ]
  exact ((Fits.base (f p)).add (fits_keys F t)).check (by omega) x

theorem driven_wave (g : Steps → Stem (C ⥤ D)) (u v)
    (hl : ∀ p, g (p+left) = g p + u)
    (hr : ∀ p, g (p+right) = g p + v) (z : V C d) :
    Driven (R := Pitch D) volume (wave g z) := by
  induction z using table_ind with
  | zero => simpa only [show wave g (0 : V C d) = 0 by ext; simp [wave]] using Driven.zero
  | add z z' h h' =>
    rw [show wave g (z+z') = wave g z + wave g z' from funext fun _ => map_add ..]
    exact h.add h'
  | seat X x =>
    let pre := prePlant (C := D) (dine X)
    rw [show wave g (run (dine X) x) = wave (fun p => pre (g p)) x from
      funext fun _ => echo_pre ..]
    obtain ⟨_,h,h'⟩ := frequency (fun p => pre (g p)) x left (pre u) (by simp [hl])
    obtain ⟨_,k,k'⟩ := frequency (fun p => pre (g p)) x right (pre v) (by simp [hr])
    exact Driven.pair h k h' k'

theorem driven_double (u v : Stem (C ⥤ D)) (z : V C d) :
    Driven (R := Pitch D) volume (wave (fun p => p.1 • u + p.2 • v) z) := by
  refine driven_wave _ u v ?_ ?_ z
  · intro p; simp [left, add_nsmul]; exact add_right_comm ..
  · intro p; simp [right, add_nsmul, add_assoc]

end BSD.P6.PathMark.Paint

end
end OAI.NumberTheory.BirchSwinnertonDyer
