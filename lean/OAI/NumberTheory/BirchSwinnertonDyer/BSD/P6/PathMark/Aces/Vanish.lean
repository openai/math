module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Horizon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Wood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Frequency

/-!
# Horizontal vanishing by frequency

Splitting one axis gives two summands whose multiplicities can vary
independently. The recurrence for these multiplicities and additivity on the
diagonal imply `chord_vanish` in positive horizontal degree.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Ship C]
variable {A : Aces C} [Plain A] {k : ℕ} {d : ℤ}

/-- Horizontal additivity. -/
theorem chord_double {x : Deck A.double k d} (hx : x ∈ A.double.chord _ _) :
    run (A.joinOK.on k) x - (run (A.double_fst.on k) x + run (A.double_snd.on k) x)
      ∈ A.noise k d :=
  A.splitBraid.chord_add A.chip hx

/-- n copies act as n on horizontal homology. -/
theorem chord_copies {x : Deck A k d} (hx : x ∈ A.chord _ _) (n : ℕ) :
    echo (n • bud (𝟭 (A.Tube k))) x - n • x ∈ A.noise _ _ := by
  suffices ∃ F, ∃ hf : A.OK A F, bud (hf.on k) = n • bud (𝟭 _) ∧
      run (hf.on k) x - n • x ∈ A.noise k d by
    obtain ⟨F,hf,e,h⟩ := this; rw [← e]; exact h
  induction n with
  | zero =>
    refine ⟨_, A.chip.ok A, by rw [zero_smul]; rfl, ?_⟩
    rw [A.chip.on_ok, run_const _ (groove_aug (chord_le hx)),zero_smul,sub_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨F,hf,e,h⟩ := ih
    refine ⟨_, hf.mate (ok_id A), ?_, ?_⟩
    · rw [OK.bud_mate hf (ok_id A),e,succ_nsmul,on_id]

    · have h' := chord_double ((hf.double (ok_id A)).chord_run hx)
      rw [run_run,run_run,run_run] at h'
      change run ((hf.mate (ok_id A)).on k) x - (run (hf.on k) x + run (𝟭 _) x) ∈ _ at h'
      rw [run_id] at h'
      rw [succ_nsmul, ← sub_add_sub_cancel _ (run (hf.on k) x + x), add_sub_add_right_eq_sub]
      exact Submodule.add_mem _ h' h

theorem route_light (s : Pitch (A.Tube k)) {x : Deck A k d} (hx : x ∈ Light _ _) :
    route (A.bind k) s x ∈ Light _ _ := by
  induction s using pitch_ind with
  | obj => rw [route_note]; exact light_run _ hx
  | add s t h g =>
    rw [map_add, LinearMap.add_apply]; exact (Light _ _).add_mem h g
  | smul c s h =>
    rw [map_smul,LinearMap.smul_apply]; exact (Light _ _).smul_mem c h

theorem route_face (s : Pitch (A.Tube (k+1))) (x : Deck A (k+1) d) (i a) :
    run (A.double.face i a) (route (A.bind _) s x) =
      route (A.bind _) (octave (A.face i a) s) (run (A.face i a) x) := by
  induction s using pitch_ind with
  | obj =>
    rw [route_note, octave_note, plant_bud, route_note, run_run, run_run,
      Functor.assoc, bind_face, ← Functor.assoc, sectL_prod,Functor.assoc]
  | _ => simp_all

theorem route_chord (s : Pitch (A.Tube (k+1))) (eqs : ∀ i, octave (A.face i M) s =
      octave (A.face 0 M) s)
    {x : Deck A (k+1) d} (hx : x ∈ A.chord _ _) :
    route (A.bind _) s x ∈ A.double.chord _ _ := by
  obtain ⟨h0,h⟩ := groove.mp (chord_le hx)
  refine chord_mem.mpr ⟨groove.mpr ⟨route_light _ h0,fun i a ha => ?_⟩,?_⟩
  · rw [route_face,h i a ha,map_zero]
  · rw [score_apply]
    simp only [route_face, eqs, ← map_smul, ← map_sum]
    simp only [map_smul,← score_apply,(chord_mem.mp hx).2, map_zero]

theorem route_fst (s : Pitch (A.Tube k)) (x : Deck A k d) :
    run (A.double_fst.on k) (route (A.bind k) s x) = volume s • x := by
  induction s using pitch_ind with
  | obj =>
    rw [route_note,run_run,volume_note,one_smul]
    exact run_id x
  | _ => simp_all [add_smul,mul_smul]

theorem route_snd (s : Pitch (A.Tube k)) {x : Deck A k d} (hx : V.aug x = 0) :
    run (A.double_snd.on k) (route (A.bind k) s x) = 0 := by
  induction s using pitch_ind with
  | obj Y => rw [route_note,run_run]; exact run_const Y hx
  | _ => simp_all

theorem route_join (s : Pitch (A.Tube k)) (x : Deck A k d) :
    run (A.joinOK.on k) (route (A.bind k) s x) = s • x := by
  induction s using pitch_ind with
  | obj Y => rw [route_note,run_run,note_obj]; rfl
  | add s t h g => simp [h,g,add_smul]
  | smul c s h => rw [map_smul,LinearMap.smul_apply,map_smul,h,smul_assoc]

theorem chord_pitch (s : Pitch (A.Tube (k+1))) (eqs : ∀ i, octave (A.face i M) s =
      octave (A.face 0 M) s)
    {x : Deck A (k+1) d} (hx : x ∈ A.chord _ _) :
    s • x - volume s • x ∈ A.noise _ _ := by
  have h := chord_double (route_chord s eqs hx)
  rwa [route_join,route_fst,route_snd _ (groove_aug (chord_le hx)),add_zero] at h

/-! ### Finite symmetry: permute axes -/

omit [Preadditive C] [Ship C] [Plain A] in
def shuffle (A : Aces C) (g : Equiv.Perm (Fin k)) : A.Tube k ⥤ A.Tube k :=
  mount A (A.exposeTube k ⋙ (Functor.whiskeringLeft ..).obj (project g))
    (fun x i f h => x.sharp (show Line (g.symm i) (f ⋙ project g) from {
      here := fun a => by simp [h.here]
      there := fun j hj => h.there (g j) (fun e => hj ((g.eq_symm_apply).mpr e))
    }))

omit [Ship C] [Plain A] in
instance (g : Equiv.Perm (Fin k)) : (A.shuffle g).Additive := ⟨rfl⟩

omit [Preadditive C] [Ship C] [Plain A] in
theorem align (A : Aces C) (i j : Fin (k+1)) :
    ∃ g, A.shuffle g ⋙ A.face i M = A.face j M := by
  let g := (finSuccEquiv' j).trans (finSuccEquiv' i).symm
  have e : pin i M ⋙ project g = pin j M := by
    apply gridExt; intro x z
    cases z using j.succAboveCases <;> simp [g]
  exact ⟨g, tubeEmb.ext (congrArg
    (fun f => A.exposeTube _ ⋙ (Functor.whiskeringLeft ..).obj f) e)⟩

def symmetry (A : Aces C) [Plain A] (k) :
    Resonance.Deck (R := Pitch (A.Tube k)) (Equiv.Perm (Fin k)) volume where
  turn g := octave (A.shuffle g)
  aug g x := by induction x using pitch_ind <;> simp_all
  id := ⟨1, fun x => by
    induction x using pitch_ind with
    | obj => rw [octave_note, plant_bud]; rfl
    | _ => simp_all⟩
  perm g := ⟨Equiv.mulLeft g, fun h x => by
    induction x using pitch_ind with
    | obj => rw [octave_note,octave_note,octave_note]; rfl
    | _ => simp_all⟩

theorem symmetric_faces (s : Pitch (A.Tube (k+1))) (hs : s ∈ (symmetry A _).inv)
    (i) : octave (A.face i M) s = octave (A.face 0 M) s := by
  obtain ⟨g,hg⟩ := align A i 0
  have e : octave (A.shuffle g) s = s := hs g
  conv_lhs => rw [← e]
  clear hs e
  induction s using pitch_ind with
  | obj X =>
    rw [octave_note,plant_bud,octave_note,plant_bud,octave_note,plant_bud]
    exact congrArg (fun x => note (bud x)) (Functor.congr_obj hg X)
  | _ => simp_all

variable [Linear ℚ C]

/-- Positive horizontal homology vanishes. -/
theorem chord_vanish : A.chord (k+1) d ≤ A.noise (k+1) d := by
  intro x hx
  obtain ⟨l,r,i,p,h⟩ := squeeze_axis (A := A) (0 : Fin (k+1))
  let f := A.face 0 L ⋙ l
  let g := A.face 0 R ⋙ r
  refine (driven_double (bud f) (bud g) x).stop (symmetry A _)
    (A.chord _ _) (A.noise _ _) noise_le ?_ ?_ x hx ?_ ?_ ?_
  · intro s hs y hy
    have e := noise_le (chord_pitch s (symmetric_faces s hs) hy)
    exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ hy)).mp e
  · intro s hs h0 y hy
    simpa [h0] using chord_pitch s (symmetric_faces s hs) hy
  · intro a
    have e := echo_pre (A.face 0 L) (a • bud l) x
    rw [(groove.mp (chord_le hx)).2 _ _ (by decide),map_zero,map_nsmul,pre_bud] at e
    simp only [wave,zero_smul,add_zero]
    exact e.symm
  · intro b
    have e := echo_pre (A.face 0 R) (b • bud r) x
    rw [(groove.mp (chord_le hx)).2 _ _ (by decide),map_zero,map_nsmul,pre_bud] at e
    simp only [wave,zero_smul,zero_add]
    exact e.symm
  · intro n
    have eq : run (mate f g) x = x := by
      unfold f g
      rw [← triangular i p h, run_id]
    have e := echo_pre (mate f g) (n • bud (𝟭 _)) x
    rw [eq,map_nsmul,pre_bud,Functor.comp_id,bud_mate,smul_add] at e
    change echo (n • bud f + n • bud g) x - n • x ∈ _
    rw [← e]
    exact chord_copies hx n


/-- Left-edge boundaries are precisely the direct sum defects. -/
theorem noise_bare (x : Light C d) :
    run A.bare x ∈ A.noise 0 d ↔ ∃ y, deficit (parcel C) y = x := by
  constructor
  · rintro ⟨z,hz,e⟩
    rw [score_apply,Fin.sum_univ_one,Fin.val_zero,sgn_zero,one_smul] at e
    let l := A.face (0 : Fin 1) L
    let r := A.face (0 : Fin 1) R
    have hl : run l z = 0 := (groove.mp hz).2 _ _ (by decide)
    have hr : run r z = 0 := (groove.mp hz).2 _ _ (by decide)
    obtain ⟨i,p,h⟩ := squeeze_face (A := A) (0 : Fin 1)
    rw [triangular i p h] at e
    change run (mate l r) z = _ at e
    let u := (l ⋙ A.peel).prod' (r ⋙ A.peel)
    refine ⟨pale u ⟨z,groove_light hz⟩, Subtype.ext ?_⟩
    change run (parcel C).join (run u z) -
        run (CategoryTheory.Prod.fst _ _) (run u z) -
        run (CategoryTheory.Prod.snd _ _) (run u z) = _
    rw [run_run,run_run,run_run]
    change run (mate l r ⋙ A.peel) z - run (l ⋙ A.peel) z - run (r ⋙ A.peel) z = _
    simp only [← run_run,e,hl,hr,map_zero,sub_zero]
    rw [run_run,bare_peel,run_id]
  · rintro ⟨y,rfl⟩
    have h : run A.double.bare y ∈ A.double.chord 0 d :=
      groove0.mpr (light_run _ y.property)
    have e := chord_double h
    rw [run_run,run_run,run_run,A.joinOK.bare_on,A.double_fst.bare_on,
      A.double_snd.bare_on, ← run_run, ← run_run, ← run_run, ← sub_sub, ← map_sub,
      ← map_sub] at e
    exact e

end BSD.P6.PathMark.Aces

end
end OAI.NumberTheory.BirchSwinnertonDyer
