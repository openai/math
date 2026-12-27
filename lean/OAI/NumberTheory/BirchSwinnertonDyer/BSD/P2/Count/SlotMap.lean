module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.SlotRead

/-!
# Local matrix action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter CategoryTheory

namespace Count

open CountCat

variable {σ : Scale} {c c' c'' : Coords σ}
variable {h d h' d' h'' d'' : ℝ} {I : Index}

section

variable {K : Type} [SeminormedRing K] {A B : ℕ → Type}

/-- A local matrix respects ceiling and precision. -/
structure Safe (σ : Scale) (h d h' d' : ℝ) (M : ∀ n, Matrix (B n) (A n) K) : Prop where
  ceiling : LocalMatBound σ (h'-h) M
  precision : LocalMatBound σ ((h'-d')-(h-d)) M

namespace Safe

variable {M N : ∀ n, Matrix (B n) (A n) K}

theorem of_bound {b} (hM : LocalMatBound σ b M) (hc : b+h ≤ h')
    (hp : b+(h-d) ≤ h'-d') : Safe σ h d h' d' M :=
  ⟨hM.mono (by linarith),hM.mono (by linarith)⟩

theorem of_shorter (hM : LocalMatBound σ (h'-h) M) (hd : d' ≤ d) :
    Safe σ h d h' d' M := of_bound hM (by linarith) (by linarith)

theorem zero : Safe σ h d h' d' (0 : ∀ n, Matrix (B n) (A n) K) :=
  ⟨LocalMatBound.zero, LocalMatBound.zero⟩

theorem one [∀ n, DecidableEq (A n)] (hc : h ≤ h') (hp : h-d ≤ h'-d') :
    Safe σ h d h' d' (1 : ∀ n, Matrix (A n) (A n) K) :=
  of_bound LocalMatBound.one (by linarith) (by linarith)

theorem congr (hM : Safe σ h d h' d' M) (e : ∀ᶠ n in σ.f, M n = N n) :
    Safe σ h d h' d' N :=
  ⟨hM.ceiling.congr e, hM.precision.congr e⟩

theorem add (hM : Safe σ h d h' d' M) (hN : Safe σ h d h' d' N) :
    Safe σ h d h' d' (M+N) :=
  ⟨hM.ceiling.add hN.ceiling, hM.precision.add hN.precision⟩

theorem mul [∀ n, Fintype (A n)] {D : ℕ → Type} {P : ∀ n, Matrix (A n) (D n) K}
    (hM : Safe σ h' d' h'' d'' M) (hP : Safe σ h d h' d' P)
    (hA : Slow σ (fun n => Fintype.card (A n))) :
    Safe σ h d h'' d'' (fun n => M n * P n) :=
  ⟨(hM.ceiling.mul hP.ceiling hA).mono (by linarith),
   (hM.precision.mul hP.precision hA).mono (by linarith)⟩

theorem run {M : Mat c c' K} {x : Lists I c K}
    (hM : Safe σ h d h' d' M) (hx : LocalBB σ h x) :
    LocalBB σ h' (run M x) :=
  (hM.ceiling.act hx c.slow).mono (by linarith)

end Safe

end

variable {F : Level} {v : Place F} {x : Lists I c v.Completion}
variable {M N : Mat c c' v.Completion}

theorem slot_ext {Y : CountCat σ} {f g : slot c F v h d ⟶ Y}
    (h : ∀ I x, LocalBB σ h x →
      app I f (slotRead c F v h d I x) = app I g (slotRead c F v h d I x)) : f = g := by
  apply hom_ext
  intro I u
  obtain ⟨x,hx,rfl⟩ := slotRead_surj u
  exact h I x hx


theorem slotMap_read (hM : Safe σ h d h' d' M) (hx : LocalBB σ h x) :
    app I (slotMap c c' F v h d h' d' M) (slotRead c F v h d I x) =
      slotRead c' F v h' d' I (run M x) := by
  unfold slotMap
  refine GoodRule.spec ?_ ⟨x,hx,rfl,rfl⟩
  constructor
  · intro I u
    obtain ⟨x,hx,rfl⟩ := slotRead_surj u
    exact ⟨_,x,hx,rfl,rfl⟩
  · rintro I _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,e,rfl⟩
    rw [slotRead_eq (hM.run hx) (hM.run hy), ← run_sub]
    rw [slotRead_eq hy hx] at e
    exact (Near.run (by simpa using e.neg : Near σ (h-d) (x-y)) hM.precision c.slow).mono (by linarith)
  · rintro I _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
    exact ⟨x+y,hx.add hy, slotRead_add hx hy,
      by rw [run_add, slotRead_add (hM.run hx) (hM.run hy)]⟩
  · rintro I J _ _ f ⟨x,hx,rfl,rfl⟩
    rw [reindex_slotRead hx, reindex_slotRead (hM.run hx)]
    exact ⟨_,hx.reindex f,rfl,rfl⟩

theorem slotComp_read (hc : h ≤ h') (hp : h-d ≤ h'-d') (hx : LocalBB σ h x) :
    app I (slotComp c F v h d h' d') (slotRead c F v h d I x) = slotRead c F v h' d' I x := by
  classical
  rw [slotComp, slotMap_read (Safe.one hc hp) hx, one_run]

theorem slotMap_add (hM : Safe σ h d h' d' M) (hN : Safe σ h d h' d' N) :
    slotMap c c' F v h d h' d' (M+N) = slotMap c c' F v h d h' d' M + slotMap c c' F v h d h' d' N := by
  apply slot_ext
  intro I x hx
  rw [slotMap_read (hM.add hN) hx, app_add,
    slotMap_read hM hx, slotMap_read hN hx, add_run]
  exact slotRead_add (hM.run hx) (hN.run hx)

theorem slotMap_comp {D : Mat c' c'' v.Completion}
    (hM : Safe σ h d h' d' M) (hD : Safe σ h' d' h'' d'' D) :
    slotMap c c' F v h d h' d' M ≫ slotMap c' c'' F v h' d' h'' d'' D =
      slotMap c c'' F v h d h'' d'' (fun n => D n * M n) := by
  have h := hD.mul hM c'.slow
  apply slot_ext
  intro I x hx
  rw [app_comp, slotMap_read hM hx, slotMap_read hD (hM.run hx),
    run_run, slotMap_read h hx]

theorem slotMap_congr (hM : Safe σ h d h' d' M)
    (he : ∀ᶠ n in σ.f, M n = N n) :
    slotMap c c' F v h d h' d' M = slotMap c c' F v h d h' d' N := by
  have hN := hM.congr he
  apply slot_ext
  intro I x hx
  rw [slotMap_read hM hx, slotMap_read hN hx,
    slotRead_eq (hM.run hx) (hN.run hx)]
  apply Near.of_cost
  refine (cost_congr (y := 0) ?_).trans (cost_zero σ)
  filter_upwards [he] with n hn
  funext i; simp [run,hn]

theorem slotMap_zero :
    slotMap c c' F v h d h' d' 0 = 0 := by
  apply slot_ext
  intro I x hx
  rw [app_zero, slotMap_read Safe.zero hx, zero_run, slotRead_zero]

theorem slotMap_one [∀ n, DecidableEq (c n)] (hc : h ≤ h') (hp : h-d ≤ h'-d') :
    slotMap c c F v h d h' d' 1 = slotComp c F v h d h' d' := by
  apply slot_ext
  intro I x hx
  rw [slotMap_read (Safe.one hc hp) hx, one_run,
    slotComp_read hc hp hx]

theorem slotComp_refl : slotComp c F v h d h d = 𝟙 _ := by
  apply slot_ext
  intro I x hx
  rw [app_id, slotComp_read le_rfl le_rfl hx]

theorem slotComp_comp (hc : h ≤ h') (hp : h-d ≤ h'-d') (kc : h' ≤ h'') (kp : h'-d' ≤ h''-d'') :
    slotComp c F v h d h' d' ≫ slotComp c F v h' d' h'' d'' = slotComp c F v h d h'' d'' := by
  apply slot_ext
  intro I x hx
  rw [app_comp, slotComp_read hc hp hx,
    slotComp_read kc kp (hx.mono hc), slotComp_read (hc.trans kc) (hp.trans kp) hx]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
