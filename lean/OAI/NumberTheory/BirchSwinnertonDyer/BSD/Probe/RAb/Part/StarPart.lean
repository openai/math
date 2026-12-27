module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Star
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.PartOps

/-!
# Transfer of subsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal NNReal

namespace BSD.Probe.RAb.Part

open Up

universe u
variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
  {U V : (P.upScale F w).C} {X Y : ℕ → P.RAb}

/-- The subset locally consisting of represented sections lying almost everywhere
in the given subsets. -/
def star (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (A : ∀ n, (X n).Part) :
    (RAb.star F w X).Part :=
  localize (fun {U} z => ∃ x, (∀ᶠ n in F, A n (x n)) ∧ pack X U x = z)
    ⟨fun _ => 0, Eventually.of_forall (fun n => (A n).zero), pack_zero⟩

theorem star_apply (A : ∀ n, (X n).Part) (z : RAb.star F w X U) :
    star F w A z ↔ Loc (fun {V} g => ∃ x, (∀ᶠ n in F, A n (x n)) ∧
      pack X V x = (RAb.star F w X).res g z) := .rfl

theorem mem_star {A : ∀ n, (X n).Part} {x : ∀ n, X n (U n)}
    (h : ∀ᶠ n in F, A n (x n)) : star F w A (pack X U x) :=
  Loc.pure fun _ => ⟨_,h.mono (fun n hn => (A n).res _ hn),(res_pack ..).symm⟩


theorem star_pack (A : ∀ n, (X n).Part) (x : ∀ n, X n (U n)) :
    star F w A (pack X U x) ↔
      Loc (fun g => ∀ᶠ n in F, A n ((X n).res (run g n) (x n))) := by
  simp only [star_apply,res_pack]
  constructor
  · intro h
    apply h.bind
    rintro V g ⟨y,hy,e⟩
    apply (pack_eq.mp e).mono
    intro W a ha
    filter_upwards [ha,hy,run_comp a g] with n en hn k
    rw [k,(X n).res_comp, ←en]
    exact (A n).res _ hn
  · exact fun h => h.mono fun _ hn => ⟨_,hn,rfl⟩

theorem star_le {A : ∀ n, (X n).Part} {B : (RAb.star F w X).Part}
    (h : ∀ ⦃U⦄ ⦃x : ∀ n, X n (U n)⦄, (∀ᶠ n in F, A n (x n)) → B (pack X U x)) :
    star F w A ≤ B := by
  intro U z hz
  apply B.of_loc
  apply ((star_apply ..).mp hz).mono
  rintro V g ⟨x,hx,e⟩
  rw [← e]
  exact h hx

theorem star_le_all {A : ∀ n, (X n).Part} {B : (RAb.star F w X).Part}
    (h : ∀ ⦃U⦄ ⦃x : ∀ n, X n (U n)⦄, (∀ n, A n (x n)) → B (pack X U x)) :
    star F w A ≤ B := by
  classical
  apply star_le
  intro U x hx
  let y n := if A n (x n) then x n else 0

  have e : pack X U y = pack X U x := pack_congr (hx.mono fun n hn => by simp [y,hn])
  rw [←e]
  exact h (fun n => by by_cases hn : A n (x n) <;> simp [y,hn])

theorem pack_le {A B : (RAb.star F w X).Part}
    (h : ∀ U x, A (pack X U x) → B (pack X U x)) : A ≤ B := by
  intro U z hz
  apply B.of_loc
  apply (loc_pack z).mono
  rintro V g ⟨x,e⟩
  rw [←e]
  apply h
  rw [e]
  exact A.res _ hz

theorem pack_ext {A B : (RAb.star F w X).Part}
    (h : ∀ U x, A (pack X U x) ↔ B (pack X U x)) : A = B :=
  le_antisymm (pack_le fun _ _ => (h ..).mp) (pack_le fun _ _ => (h ..).mpr)

theorem star_mono_eventually {A B : ∀ n, (X n).Part}
    (h : ∀ᶠ n in F, A n ≤ B n) : star F w A ≤ star F w B :=
  star_le fun _ _ hx => mem_star ((h.and hx).mono fun _ e => e.1 e.2)

theorem star_congr {A B : ∀ n, (X n).Part}
    (h : ∀ᶠ n in F, A n = B n) : star F w A = star F w B :=
  le_antisymm (star_mono_eventually (h.mono fun _ => Eq.le))
    (star_mono_eventually (h.mono fun _ => Eq.ge))

@[gcongr] theorem star_mono {A B : ∀ n, (X n).Part}
    (h : ∀ n, A n ≤ B n) : star F w A ≤ star F w B :=
  star_mono_eventually (Eventually.of_forall h)


variable (F w)

@[simp] theorem star_top : star F w (fun n => (⊤ : (X n).Part)) = ⊤ :=
  top_unique (pack_le fun _ _ _ => mem_star (Eventually.of_forall fun _ => trivial))

@[simp] theorem star_bot : star F w (fun n => (⊥ : (X n).Part)) = ⊥ := by
  apply pack_ext
  intro U x
  simp [star_pack,pack_eq_zero]

@[simp] theorem star_zero : star F w (fun n => (0 : (X n).Part)) = 0 := star_bot F w

theorem star_inf (A B : ∀ n, (X n).Part) :
    star F w (fun n => A n ⊓ B n) = star F w A ⊓ star F w B := by
  refine le_antisymm (le_inf (star_mono fun _ => inf_le_left) (star_mono fun _ => inf_le_right))
    (pack_le ?_)
  intro U x
  simp only [inf_apply,star_pack]
  exact fun h => (h.1.and h.2).mono fun _ e => e.1.and e.2

theorem star_neg (A : ∀ n, (X n).Part) :
    star F w (fun n => -A n) = -star F w A := by
  apply pack_ext
  intro U x
  simp only [neg_apply, ←pack_neg, star_pack,PreAb.res_neg]

theorem star_preimage (B : ∀ n, (Y n).Part) (f : ∀ n, X n ⟶ Y n) :
    star F w (fun n => (B n).preimage (f n)) = (star F w B).preimage (starMap F w f) := by
  apply pack_ext; simp [star_pack]


theorem star_localize_le (p : ∀ n, {V : P.C} → X n V → Prop)
    (z : ∀ n {V}, p n (0 : X n V))
    {B : (RAb.star F w X).Part}
    (h : ∀ U x, (∀ᶠ n in F, p n (x n)) → B (pack X U x)) :
    star F w (fun n => localize (p n) (z n)) ≤ B := by
  apply star_le
  intro U x hx
  apply B.of_loc
  simp only [res_pack]
  exact (transfer_loc (fun n {_} g => p n ((X n).res g (x n))) hx).mono fun _ => h _ _

theorem star_sup (A B : ∀ n, (X n).Part) :
    star F w (fun n => A n ⊔ B n) = star F w A ⊔ star F w B := by
  refine le_antisymm (star_localize_le _ _ _ (by simp) ?_)
    (sup_le (star_mono fun _ => le_sup_left) (star_mono fun _ => le_sup_right))
  intro U x hx
  rcases Ultrafilter.eventually_or.mp hx with g | g
  · exact mono_mem le_sup_left (mem_star g)
  · exact mono_mem le_sup_right (mem_star g)

theorem star_image (A : ∀ n, (X n).Part) (f : ∀ n, X n ⟶ Y n) :
    star F w (fun n => (A n).image (f n)) = (star F w A).image (starMap F w f) := by
  apply le_antisymm
  · refine star_localize_le _ _ _ (by intros; exact ⟨0,by simp⟩) ?_
    intro U y hy
    obtain ⟨x,hx⟩ := eventually_choose (fun _ => 0) hy
    rw [←pack_congr (hx.mono fun _ e => e.2), ←starMap_pack]
    exact mem_image _ (mem_star (hx.mono fun _ e => e.1))
  · rw [image_le_iff_le_preimage,←star_preimage]
    exact star_mono fun n => (gc _).le_u_l _

theorem star_add (A B : ∀ n, (X n).Part) :
    star F w (fun n => A n + B n) = star F w A + star F w B := by
  apply le_antisymm
  · refine star_localize_le _ _ _ (by intros; exact ⟨0,0,by simp⟩) ?_
    intro U z hz
    obtain ⟨x,hx⟩ := eventually_choose (fun _ => 0) hz
    obtain ⟨y,hy⟩ := eventually_choose (fun _ => 0) hx
    rw [←pack_congr (hy.mono fun _ e => e.2.2),pack_add]
    exact mem_add (mem_star (hy.mono fun _ e => e.1)) (mem_star (hy.mono fun _ e => e.2.1))
  · rw [add_le_iff]
    intro U x y hx hy
    rw [star_apply] at hx hy ⊢
    apply (hx.and hy).mono
    rintro V g ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
    exact ⟨fun n => u n + v n,(hu.and hv).mono (fun _ e => mem_add e.1 e.2),by simp [eu,ev]⟩

theorem star_sub (A B : ∀ n, (X n).Part) :
    star F w (fun n => A n - B n) = star F w A - star F w B := by
  simp only [sub_eq_add_neg,star_add,star_neg]

end BSD.Probe.RAb.Part

end OAI.NumberTheory.BirchSwinnertonDyer
