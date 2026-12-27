module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Face


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Tape
open H SharedCat
variable {A : Arith} {w v : ℝ}

def rehearsal (n : ℕ) : Beat :=
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, n, by positivity⟩

namespace Rhythm
variable (R : Rhythm A) {d e : Beat}

/-- Transition to a higher beat (same primes). -/
def next (w) (h : d.a ≤ e.a) (hr : e.r = d.r) (ht : e.t = d.t) :
    R.V w d ⟶ R.V w e :=
  R.lift w e (R.fst w d ≫ R.radix d.r _ _) (R.snd w d ≫ R.radix d.t _ _) (by
    let z := w + d.a + e.a
    have h' : w + d.a ≤ w + e.a := by gcongr
    rw [hr, ht, Category.assoc, Category.assoc,
      R.radix_comm (v' := z) _ _ h' (e.le _) (by unfold z; ring),
      R.radix_comm (v' := z) d.t d.r h' (e.le _) (by unfold z; ring)]
    have hz : w + d.a + d.a ≤ z := by unfold z; gcongr
    have hz' : z ≤ w + e.a + e.a := by unfold z; gcongr
    rw [← R.radix_comp_assoc d.t (d.le _) hz,
      ← R.radix_comp_assoc d.r (d.le _) hz,
      R.condition_assoc,
      R.radix_comm (v' := z) d.t d.r hz hz' (by unfold z; ring)])

lemma rehearsal_le (n : ℕ) : (rehearsal n).a ≤ (rehearsal (n+1)).a :=
  Nat.cast_le.mpr n.le_succ

def step (w n) : R.V w (rehearsal n) ⟶ R.V w (rehearsal (n+1)) :=
  R.next w (rehearsal_le n) rfl rfl

@[reassoc] lemma step_fst (w n) :
    R.step w n ≫ R.fst _ _ =
    R.fst _ _ ≫ R.radix (rehearsal n).r _ _ := by
  rw [step, next, lift_fst]

instance (w n) : Mono (R.step w n) := by
  refine @mono_of_mono _ _ _ _ _ _ (R.fst _ _) ?_
  rw [step_fst]
  have := R.mono_radix (rehearsal n).r
    (add_le_add le_rfl (rehearsal_le n) : w + _ ≤ _)
  infer_instance

instance (d : Beat) (r) (h : w ≤ v) : Mono (R.shift d r h) := by
  refine @mono_of_mono _ _ _ _ _ _ (R.fst _ _) ?_
  rw [shift_fst]
  have := R.mono_radix r (by gcongr : w + d.a ≤ v + d.a)
  infer_instance

@[reassoc] lemma step_shift (r) (h : w ≤ v) (n : ℕ) :
    R.step w n ≫ R.shift _ r h = R.shift _ r h ≫ R.step v n := by
  rw [← cancel_mono (R.fst _ _), Category.assoc, Category.assoc,
    shift_fst, step_fst_assoc, step_fst, shift_fst_assoc,
    R.radix_comm _ r _ _ (v' := v + (rehearsal n).a) (by ring)] <;>
    gcongr
  exact rehearsal_le _

/-- All widths, even negative where there is no joint epi guarantee.
The monicity of projection already forces the other side. -/
lemma balance {m : ℝ}
    (h : mass (R.obj (w+d.a)) = m)
    (h' : mass (R.obj (w+d.a+d.a)) = m) :
    mass (R.V w d) = m ∧
      2 * deg (R.obj (w+d.a)) - deg (R.obj (w+d.a+d.a)) ≤ deg (R.V w d) := by
  let f : R.obj (w+d.a) ⊞ R.obj (w+d.a) ⟶ R.obj (w+d.a+d.a) :=
    (R.koszul w d).g
  let e : R.V w d ≅ Limits.kernel f :=
    (R.koszul w d).cyclesIsKernel.conePointUniqueUpToIso (limit.isLimit _)
  have hi : mass (imageSubobject f : A.C) = mass (R.obj (w+d.a+d.a)) := by
    apply le_antisymm (mass_le_of_mono (imageSubobject f).arrow)
    have le := mass_le_of_mono (R.fst w d)
    rw [mass_iso e, mass_kernel, mass_biprod] at le
    linarith
  refine ⟨?_, ?_⟩
  · rw [mass_iso e, mass_kernel, mass_biprod, hi, h, h']
    ring
  · rw [deg_iso e, deg_kernel, deg_biprod, two_mul]
    exact sub_le_sub_left (deg_le_of_mono (imageSubobject f).arrow hi) _

end Rhythm

variable {T : Tape A} [T.Base] {p q t : Profile}

namespace Echo
variable (hp : T.Echo p)

lemma late (w) : ∀ᶠ n in atTop,
    mass (hp.rhythm.V w (rehearsal n)) = p.mu ∧
    2 * deg (hp.rhythm.obj (w+n)) - deg (hp.rhythm.obj (w+n+n)) ≤
      deg (hp.rhythm.V w (rehearsal n)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (p.mu - w))] with n hn
  have hl : p.mu ≤ w + (rehearsal n).a := by
    rw [add_comm, ← sub_le_iff_le_add]
    exact hn
  exact hp.rhythm.balance (hp.mass hl) (hp.mass (hl.trans ((rehearsal n).le _)))

lemma tends (w) : Tendsto (fun n : ℕ =>
    2 * deg (hp.rhythm.obj (w+n)) - deg (hp.rhythm.obj (w+n+n))) atTop
    (𝓝 (w * p.nu + T.overtone p)) := by
  have h : Tendsto (fun u => deg (hp.rhythm.obj u) - u * p.nu) atTop
      (𝓝 (T.overtone p)) := by
    simpa only [Tuned.rhythm, deg_face] using hp.tendsto
  have hv : Tendsto (fun n : ℕ => w + (n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hud := h.comp (hv.atTop_add_atTop tendsto_natCast_atTop_atTop)
  have key := (((h.comp hv).const_mul 2).sub hud).const_add (w * p.nu)
  simp only [Function.comp_def, two_mul, add_sub_cancel_right] at key
  refine key.congr ?_
  intro
  ring

lemma tends_good (hw : 0 ≤ w) :
    Tendsto (fun n => deg (hp.rhythm.V w (rehearsal n))) atTop
      (𝓝 (w * p.nu + T.overtone p)) :=
  (hp.tends w).congr fun _ => (hp.rhythm.deg_V _ hw).symm

/-- Bound negative widths by shifting to width zero. -/
lemma converges (w) :
    ∃ x, Tendsto (fun n => deg (hp.rhythm.V w (rehearsal n))) atTop (𝓝 x) := by
  let u := max w 0
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hp.late w).and (hp.late u))
  refine ⟨_, (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup ?_ ?_)⟩
  · refine monotone_nat_of_le_succ fun n => ?_
    rw [show n+1+N = n+N+1 by omega]
    exact deg_le_of_mono (hp.rhythm.step _ _) ((hN _ (by omega)).1.1.trans
      (hN _ (by omega)).1.1.symm)
  · obtain ⟨x, hx⟩ := (hp.tends_good (le_max_right w 0)).bddAbove_range
    refine ⟨x, ?_⟩
    rintro _ ⟨n,rfl⟩
    have h := hN (n+N) (by omega)
    let f := hp.rhythm.shift (rehearsal (n+N)) (rehearsal 0).r (le_max_left w 0)
    exact (deg_le_of_mono f (h.1.1.trans h.2.1.symm)).trans (hx ⟨_,rfl⟩)

lemma build [ChainComplete A] (w) :
    Nonempty (Canopy (fun n => hp.rhythm.V w (rehearsal n)) (hp.rhythm.step w)) := by
  obtain ⟨x, h⟩ := hp.converges w
  apply exists_canopy _ _ _ h
  filter_upwards [hp.late w, (tendsto_add_atTop_nat 1).eventually (hp.late w)] with n hn hn'
  exact isIso_of_mono_of_len_le _ (hn'.1.trans hn.1.symm).le

variable (hq : T.Echo q) (h : q ≤ᵐ[volume] p)

def res (w) : hp.rhythm.obj w ⟶ hq.rhythm.obj w :=
  faceMap (𝟙 _) _ _

include h in
@[reassoc] lemma π_res (w) : hp.π w ≫ hp.res hq w = hq.π w :=
  (faceπ_faceMap (hq.rational _) (by
    rw [pushCut_id]
    exact T.kernel_anti_ae _ hq.nonneg hp.nonneg h)).trans (Category.id_comp _)

include h in
@[reassoc] lemma res_radix (r) (l : w ≤ v) :
    hp.res hq w ≫ hq.rhythm.radix r w v =
      hp.rhythm.radix r w v ≫ hp.res hq v := by
  rw [← cancel_epi (hp.π _), hp.π_res_assoc hq h, hq.faceπ_radix _ l,
    hp.faceπ_radix_assoc _ l, hp.π_res hq h]

def slice (w d) : hp.rhythm.V w d ⟶ hq.rhythm.V w d :=
  -- Interpreted when the profiles are ordered.
  Classical.epsilon fun g =>
    g ≫ hq.rhythm.fst _ _ = hp.rhythm.fst _ _ ≫ hp.res hq _

include h in
@[reassoc] lemma slice_fst (w d) :
    hp.slice hq w d ≫ hq.rhythm.fst _ _ = hp.rhythm.fst _ _ ≫ hp.res hq _ := by
  unfold slice
  refine Classical.epsilon_spec
    (p := fun g => g ≫ _ = _) ⟨_, hq.rhythm.lift_fst _ _ _ (hp.rhythm.snd _ _ ≫ hp.res hq _) ?_⟩
  rw [Category.assoc, Category.assoc, hp.res_radix hq h _ (d.le _),
    hp.res_radix hq h _ (d.le _), hp.rhythm.condition_assoc]

include h in
@[reassoc] lemma step_slice (w n) :
    hp.rhythm.step w n ≫ hp.slice hq _ _ =
      hp.slice hq _ _ ≫ hq.rhythm.step w n := by
  rw [← cancel_mono (hq.rhythm.fst _ _), Category.assoc, Category.assoc,
    hp.slice_fst hq h, Rhythm.step_fst_assoc, Rhythm.step_fst,
    hp.slice_fst_assoc hq h, hp.res_radix hq h]
  gcongr
  exact Rhythm.rehearsal_le _

include h in
@[reassoc] lemma unit_slice (w d) :
    hp.rhythm.unit w d ≫ hp.slice hq _ _ = hp.res hq w ≫ hq.rhythm.unit _ _ := by
  rw [← cancel_mono (hq.rhythm.fst _ _), Category.assoc, Category.assoc,
    hp.slice_fst hq h, Rhythm.unit_fst_assoc, Rhythm.unit_fst,
    hp.res_radix hq h _ (d.le _)]

lemma slice_self (w d) : hp.slice hp w d = 𝟙 _ := by
  have e : hp.res hp (w + d.a) = 𝟙 _ := faceMap_id _
  rw [← cancel_mono (hp.rhythm.fst _ _), hp.slice_fst hp (EventuallyEq.rfl.le), e,
    Category.comp_id, Category.id_comp]

include h in
@[reassoc] lemma slice_comp (ht : T.Echo t) (k : t ≤ᵐ[volume] q) (w d) :
    hp.slice hq w d ≫ hq.slice ht w d = hp.slice ht w d := by
  have e : hp.res hq (w+d.a) ≫ hq.res ht (w+d.a) = hp.res ht (w+d.a) := by
    rw [← cancel_epi (hp.π _), hp.π_res_assoc hq h, hq.π_res ht k, hp.π_res ht (k.trans h)]
  rw [← cancel_mono (ht.rhythm.fst _ _), Category.assoc,
    hq.slice_fst ht k, hp.slice_fst_assoc hq h, e, hp.slice_fst ht (k.trans h)]

include h in
@[reassoc] lemma slice_shift (d r) (l : w ≤ v) :
    hp.slice hq w d ≫ hq.rhythm.shift d r l =
      hp.rhythm.shift d r l ≫ hp.slice hq v d := by
  rw [← cancel_mono (hq.rhythm.fst _ _), Category.assoc, Category.assoc,
    Rhythm.shift_fst, hp.slice_fst_assoc hq h, hp.res_radix hq h, hp.slice_fst hq h,
    Rhythm.shift_fst_assoc]
  gcongr

end Echo

namespace Choir

/-- Canopies chosen at every valid profile and width; elsewhere just
want a default bundle. Thus all maps are easy to totalize, even
restrictions between profiles. -/
structure Balcony (T : Tape A) [T.Base] where
  obj (w : ℝ) (p : Profile) : A.C
  bundle (w : ℝ) (p : Profile) : Bundle (obj w p)
  row {p : Profile} (hp : T.Echo p) (w : ℝ) (n : ℕ) : hp.rhythm.V w (rehearsal n) ⟶ obj w p
  step {p : Profile} (hp : T.Echo p) (w : ℝ) (n : ℕ) :
    hp.rhythm.step w n ≫ row hp w (n+1) = row hp w n
  large {p : Profile} (hp : T.Echo p) (w : ℝ) :
    ∀ᶠ n in atTop, IsIso (A.η.map (row hp w n))
  tight {p : Profile} (hp : T.Echo p) (w : ℝ) :
    Tendsto (fun n => deg (hp.rhythm.V w (rehearsal n))) atTop (𝓝 (deg (obj w p)))

attribute [instance] Balcony.bundle
attribute [reassoc] Balcony.step

variable (b : Balcony T) (hp : T.Echo p) (hq : T.Echo q)

namespace Balcony

instance [ChainComplete A] : Nonempty (Balcony T) := by
  have roof (w : ℝ) (p : Profile) : ∃ X : A.C, Bundle X ∧
      ∀ hp : T.Echo p, ∃ f : ∀ n, hp.rhythm.V w (rehearsal n) ⟶ X,
        (∀ n, hp.rhythm.step w n ≫ f (n+1) = f n) ∧
        (∀ᶠ n in atTop, IsIso (A.η.map (f n))) ∧
        Tendsto (fun n => deg (hp.rhythm.V w (rehearsal n))) atTop (𝓝 (deg X)) := by
    by_cases h : T.Echo p
    · obtain ⟨c⟩ := h.build w
      exact ⟨_, c.bundle, fun _ => ⟨_, c.comp, c.large, c.tight⟩⟩
    · exact ⟨T.obj w, inferInstance, fun hp => False.elim (h hp)⟩
  choose X bun hx using roof
  choose f hf hg he using hx
  exact ⟨⟨X, bun, fun hp w => f w _ hp, fun hp w => hf w _ hp,
    fun hp w => hg w _ hp, fun hp w => he w _ hp⟩⟩

def roof (w) : Canopy (fun n => hp.rhythm.V w (rehearsal n)) (hp.rhythm.step w) :=
  ⟨_, b.bundle w _, b.row hp w, b.step hp w, b.large hp w, b.tight hp w⟩

instance (w n) : Mono (b.row hp w n) := by
  obtain ⟨m,hi,le⟩ := ((b.large hp w).and (eventually_ge_atTop n)).exists
  have hm : Mono (b.row hp w m) := Bundle.mono_of_map inferInstance inferInstance
  clear hi
  induction le using Nat.decreasingInduction with
  | self => exact hm
  | of_succ k _ ih =>
    rw [← b.step]
    infer_instance

include hp in
lemma ext {Y : A.C} [Bundle Y] {g h : b.obj w p ⟶ Y}
    (he : ∀ n, b.row hp w n ≫ g = b.row hp w n ≫ h) : g = h :=
  (b.roof hp w).ext he

open Classical in
/-- Induce the maps via canopy descent. Intertwining (next lemmas)
suffices to read off all the compatibilities. -/
abbrev showpiece : Arrangement T where
  X := b.obj
  bundle := b.bundle
  ι w p := if hp : T.Echo p then hp.rhythm.unit _ _ ≫ b.row hp w 0 else 0
  φ r w v p :=
    if h : T.Echo p ∧ w ≤ v then
      (b.roof h.1 w).desc fun n => h.1.rhythm.shift _ r h.2 ≫ b.row h.1 v n
    else 0
  restrict w p q :=
    if h : T.Echo p ∧ T.Echo q then
      (b.roof h.1 w).desc fun n => h.1.slice h.2 _ _ ≫ b.row h.2 w n
    else 0

lemma unit (w) : b.showpiece.ι w p = hp.rhythm.unit _ _ ≫ b.row hp w 0 := by
  unfold showpiece
  exact _root_.dite_eq_left hp

@[reassoc] lemma row_φ (r) (l : w ≤ v) (n) :
    b.row hp w n ≫ b.showpiece.φ r w v p =
      hp.rhythm.shift _ r l ≫ b.row hp v n := by
  dsimp [showpiece]
  rw [_root_.dite_eq_left (And.intro hp l)]
  refine (b.roof hp w).ι_desc _ ?_ n
  intro i
  rw [Rhythm.step_shift_assoc, b.step]

@[reassoc] lemma row_res (h : q ≤ᵐ[volume] p) (w n) :
    b.row hp w n ≫ b.showpiece.restrict w p q =
      hp.slice hq _ _ ≫ b.row hq w n := by
  dsimp [showpiece]
  rw [_root_.dite_eq_left (And.intro hp hq)]
  refine (b.roof hp w).ι_desc _ ?_ n
  intro i
  rw [hp.step_slice_assoc hq h, b.step]

include hp in
lemma laws : Laws b.showpiece p where
  rank w := by
    obtain ⟨n,hi,e,_⟩ := ((b.large hp w).and (hp.late w)).exists
    exact (len_iso (asIso (A.η.map (b.row hp w n)))).symm.trans e
  degree_ge w := le_of_tendsto_of_tendsto (hp.tends w) (b.tight hp w)
    ((hp.late w).mono fun _ h => h.2)
  degree hw := tendsto_nhds_unique (b.tight hp _) (hp.tends_good hw)
  mono_ι w := by
    rw [b.unit hp]
    change Mono (hp.rhythm.unit _ _ ≫ b.row hp w 0)
    infer_instance
  mono_φ r w v l := by
    obtain ⟨n, hi⟩ := (b.large hp w).exists
    let f := b.row hp w n
    let g : b.obj w p ⟶ b.obj v p := b.showpiece.φ r w v p
    have : Mono (f ≫ g) := by
      unfold f g
      rw [b.row_φ hp r l]
      infer_instance
    have : Mono (A.η.map g) := by
      rw [← IsIso.inv_hom_id_assoc (A.η.map f) (A.η.map g), ← Functor.map_comp]
      infer_instance
    exact Bundle.mono_of_map (b.bundle ..) this
  self r w := by
    refine b.ext hp fun n => ?_
    have e : hp.rhythm.shift (rehearsal n) r (le_refl w) = 𝟙 _ := by
      rw [← cancel_mono (hp.rhythm.fst _ _), Rhythm.shift_fst, Rhythm.radix_self,
        Category.id_comp, Category.comp_id]
    rw [b.row_φ hp r (le_refl w), e, Category.id_comp, Category.comp_id]
  comp r w v u h k := by
    refine b.ext hp fun n => ?_
    have e : hp.rhythm.shift (rehearsal n) r h ≫ hp.rhythm.shift _ r k =
        hp.rhythm.shift _ r (h.trans k) := by
      rw [← cancel_mono (hp.rhythm.fst _ _), Category.assoc, Rhythm.shift_fst,
        Rhythm.shift_fst_assoc, Rhythm.shift_fst, Rhythm.radix_comp] <;> gcongr
    rw [b.row_φ_assoc hp r h, b.row_φ hp r k, ← Category.assoc, e, b.row_φ hp r (h.trans k)]
  commute r s w v u v' h k e := by
    refine b.ext hp fun n => ?_
    have h' : w ≤ v' := by linarith
    have k' : v' ≤ u := by linarith
    have sq : hp.rhythm.shift (rehearsal n) r h ≫ hp.rhythm.shift _ s k =
        hp.rhythm.shift _ s h' ≫ hp.rhythm.shift _ r k' := by
      rw [← cancel_mono (hp.rhythm.fst _ _), Category.assoc, Category.assoc,
        Rhythm.shift_fst, Rhythm.shift_fst, Rhythm.shift_fst_assoc, Rhythm.shift_fst_assoc,
        Rhythm.radix_comm _ r s (v' := v'+(rehearsal n).a) _ _ (by linarith)] <;> gcongr
    rw [b.row_φ_assoc hp r h, b.row_φ hp s k,
      b.row_φ_assoc hp s h', b.row_φ hp r k', ← Category.assoc, sq, Category.assoc]
  face r w v h := by
    rw [b.unit hp, b.unit hp]
    change (hp.rhythm.unit _ _ ≫ b.row hp w 0) ≫ _ =
      hp.rhythm.radix r w v ≫ hp.rhythm.unit _ _ ≫ _
    rw [Category.assoc, b.row_φ hp r h, Rhythm.unit_shift_assoc]
  res_self w := by
    refine b.ext hp fun n => ?_
    rw [b.row_res hp hp (EventuallyEq.rfl.le), hp.slice_self,
      Category.id_comp, Category.comp_id]
  res_comp hq ht h k w := by
    refine b.ext hp fun n => ?_
    rw [b.row_res_assoc hp hq h, b.row_res hq ht k, hp.slice_comp_assoc hq h ht k,
      b.row_res hp ht (k.trans h)]
  res_φ hq h r w v l := by
    refine b.ext hp fun n => ?_
    rw [b.row_res_assoc hp hq h, b.row_φ hq r l, hp.slice_shift_assoc hq h,
      b.row_φ_assoc hp r l, b.row_res hp hq h]
  res_face hq h w := by
    rw [b.unit hp, b.unit hq]
    change (hp.rhythm.unit _ _ ≫ b.row hp w 0) ≫ _ =
      hp.res hq w ≫ hq.rhythm.unit _ _ ≫ _
    rw [Category.assoc, b.row_res hp hq h, hp.unit_slice_assoc hq h]

end Balcony

public theorem assemble [ChainComplete A] (T : Tape A) [T.Base] :
    ∃ S : Arrangement T, ∀ p, T.Echo p → Laws S p := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Balcony T))
  exact ⟨b.showpiece, fun _ => b.laws⟩

end Choir
end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
