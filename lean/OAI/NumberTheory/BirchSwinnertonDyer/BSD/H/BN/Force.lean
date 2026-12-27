module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Ledger

/-!
# Installing already-paid observations to force facts about the port
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z} {L D : Type}
variable {c : ι → Base} {r : Feed v D} {w : World v} {b : ℝ} {t : TestWord K D}

structure Vocal (c : ι → Base) (r : Feed v D) : Prop where
  air : OnAir ⊥ c r
  cheap {x : D → K} {b} (h : ∀ i, Deep b (x i)) :
    Cheap (⊥ : World v) (locs c) b (beam r x)

lemma Vocal.of_supply [Finite L] {r : Feed v L} {s : L → D}
    (held : ∀ᶠ i in z.ul, (v.s i).bg.Holds (locs c i) (s ∘ r i)) :
    Vocal c (offer (v := v) r s) := by
  have cheap (x : D → K) (a : ℝ) (h : ∀ l, Deep a (x (s l))) :
      Cheap (⊥ : World v) (locs c) a (beam (offer r s) x) := by
    rw [show beam (v := v) (offer r s) x = sym v (fun i l => x (s (r i l))) from
      funext fun i => by rw [beam_apply,sym_apply]; rfl]
    refine Cheap.held ?_ (.of_forall fun i l => h _)
    filter_upwards [held] with i hi l m e
    exact congrArg x (hi e)
  refine ⟨fun x => ?_,fun h => cheap _ _ fun _ => h _⟩
  obtain ⟨_,d⟩ := finite_deep (x ∘ s)
  exact (cheap x _ d).val.bounded

lemma Trial.vocal [Finite L] {F : Reel ι K L} (τ : Trial z F)
    {s : L → D} (held : z.Holds F (locs c) s) :
    Vocal c (τ.feed s) :=
  Vocal.of_supply (τ.holds held)

/-- Physical meaning of a centered observation. -/
def Enforces (z : Zoom ι) (c : ι → Base) (G : Reel ι K D) (t : TestWord K D) (b : ℝ) : Prop :=
  ∀ ⦃v : View K z⦄ (r : Feed v D), Vocal c r →
    ∃ w : World v, ∃ a, (account w).Logs (bg v * pull r G) a ∧
      (w.Sound → Pin w c r t b)

lemma Enforces.upper {G : Reel ι K D} (h : Enforces z c G t b)
    (ok : Vocal c r) (k : (bg v * pull r G).Clears) {a} (l : a < b) :
    (bg v * pull r G).Upper (pull r (ping z c t a)) 0 := by
  obtain ⟨_,_,e,p⟩ := h _ ok
  exact ((p (e.clears k)).upper (ok.air.mono bot_le) l).transfer e

lemma Enforces.from_ledger [Finite L] {G : Reel ι K D} (h : Enforces z c G t b)
    (A : Ledger v) {r : Feed v L} {s : L → D}
    (held : ∀ᶠ i in z.ul, (A.f i).Holds (locs c i) (s ∘ r i))
    (k : (A * pull (offer r s) G).Clears) {a} (l : a < b) :
    (A * pull (offer r s) G).Upper (pull (offer r s) (ping z c t a)) 0 :=
  h.upper (Vocal.of_supply (v := relight A) (r := r) (s := s) held) k l

lemma erase {A B : Ledger v} {p : ι → Point}
    (held : ∀ᶠ i in z.ul, (A.f i).Holds (p i) (r i))
    (dvd : ∀ᶠ i in z.ul, B.f i ∣ A.f i) :
    ∃ C : Ledger v, (∀ᶠ i in z.ul, (C.f i).Holds (p i) (r i)) ∧ (C*B).Logs A 0 := by
  classical
  let q i := if e : B.f i ∣ A.f i then Exists.choose e else 1
  refine ⟨⟨fun i => Factor.record (p i) (r i) * q i⟩,
    .of_forall (fun i => (Factor.holds_record _ _).mul _),?_⟩
  filter_upwards [held,dvd] with i h d
  have e : A.f i = B.f i * q i := by
    rw [show q i = Exists.choose d by simp [q,d]]
    exact Exists.choose_spec d
  change Factor.record (p i) (r i) * q i * B.f i = A.f i * Factor.cash 0
  rw [mul_assoc,mul_comm (q i),← e,mul_comm _ (A.f i),h.mul_record,Factor.cash_zero,mul_one]

lemma Port.force [Finite L] {F : Reel ι K L} (M : Port z F) (live : z.Live F)
    {G : Reel ι K D} {s : L → D} (held : z.Holds F (locs c) s)
    (dvd : ∀ᶠ i in z.ul, Reel.pull s G i ∣ F i)
    (h : Enforces z c G t b) :
    Deep b (((M.eval c).comp s).hear t) := by
  rw [M.criterion live held]
  intro τ k a l
  have d : ∀ᶠ i in z.ul, (pull (τ.feed s) G).f i ∣ (bg τ.v).f i := by
    filter_upwards [dvd,τ.dvd] with i m n
    apply dvd_trans _ n
    have e := map_dvd (Factor.pull (τ.r i)) m
    rw [Reel.pull_apply,Factor.pull_pull] at e
    exact e
  obtain ⟨A,sup,e⟩ := erase (r := τ.feed s) (τ.holds held) d
  exact (h.from_ledger A sup (e.clears k) l).transfer e

lemma centered_bot (a : Archive K D) (c) (r : Feed v D) :
    (account (a.mount (.center c r 0))).Logs (bg v * pull r (showAt c a z)) (a.base z) := by
  simpa using centered_log a c r (off := 0) Colors.bot

lemma ping_enforces : Enforces z c (ping z c t b) t b := by
  intro v r ok
  refine ⟨_,_,centered_bot _ c r,fun _ => ?_⟩
  simpa using (device t).pin ok.air (off := 0) Colors.bot b

namespace Port

lemma germ_feed [Finite L] {F : Reel ι K L} (M : Port z F) (live : z.Live F)
    {s : L → D} (held : z.Holds F (locs c) s)
    {τ : Trial z F} {w : World τ.v} {x : Run τ.v} {P q}
    (r : Render w c (beam (τ.feed s)) t x)
    (deep : (M.band c).DeepAt P q b (((M.eval c).comp s).hear t)) :
    OpenAt w c P x q b := by
  have e : (beam (v := τ.v) (τ.feed s) : (D → K) → _) = fun y => τ.lamp (y ∘ s) :=
    funext (τ.feed_beam s)
  rw [e] at r
  exact M.germ live (fun i => held.comp i) r deep

lemma ping_range [Finite L] {F : Reel ι K L} {l : Lens ι K}
    (M : Port l.toZoom F) (good : l.Good F) {s : L → D}
    (held : l.Holds F (locs c) s)
    {U : Cell} {P : Page} (away : 0 ∉ U)
    {g : Plane → ℝ} (hg : Integrable g Lam)
    (bound : ∀ᵐ q ∂Lam, 0 ≤ g q ∧
      (q ∈ U → (M.band c).DeepAt P q (b - g q) (((M.eval c).comp s).hear t))) :
    l.Range F (Reel.pull s (ping l.toZoom c (.proj P U t) b)) 0 (∫ q, g q ∂Lam) := by
  let d := device (.proj P U t)
  apply range_offer good
  intro τ _
  refine ⟨_,_,centered_bot (d.probe b) c (τ.feed s), d.bill (τ.air held) Colors.bot b,
    d.toll (τ.air held) Colors.bot ?_⟩
  intro w _ x r
  have e := r
  rw [Render] at e
  obtain ⟨_,k,p⟩ := e
  refine p.toll_germ (k.bounded (τ.air held)) away hg ?_
  filter_upwards [bound] with q h
  refine ⟨h.1, fun m => M.germ_feed good.live held r ?_⟩
  simpa using (h.2 m).proj U

end Port

namespace Masking

variable {I : Type} [Fintype I]

def obs (z : Zoom ι) (c : ι → Base) (P : Page) (M : ι → Mask Plane I) : Reel ι K K :=
  fun i => (M i).fac (z.t i) (place c P i) id

def job (r : Feed v K) (c : ι → Base) (P : Page) (M : ι → Mask Plane I) : Job v I :=
  ⟨c,P,M,beam r id⟩

variable {M : ι → Mask Plane I} {r : Feed v K} {P : Page}

lemma logs {u} (fit : (job r c P M).Fits ⊥ u) :
    (account ((job r c P M).taps u)).Logs (bg v * pull r (obs z c P M)) (job r c P M).base := by
  filter_upwards [fit] with i h
  simp only [account,joint,factor,Job.taps,job,beam_apply,id_eq,Ledger.f_mul,bg,pull,obs]
  rw [Mask.taps_const _ (M i) (place c P i) _ _ h.inj h.loc, Mask.pull_fac, Mask.fac]
  simp [Job.base,mul_assoc,← Factor.cash_add]

lemma enforces {U : Cell}
    (bound : ∀ᶠ i in z.ul, ∀ q ∈ U, b ≤ (M i).profile q) :
    Enforces z c (obs z c P M : Reel ι K K) (.proj P U (.atom id)) b := by
  intro v r _
  obtain ⟨_,f⟩ := (job r c P M).any_fits ⊥
  refine ⟨_,_,logs f,?_⟩
  intro _ w le x ren
  rw [Render] at ren
  obtain ⟨_,k,p⟩ := ren
  rw [Render] at k
  have rd := Job.read (f := fun _ => b) (S := U) le
    (by filter_upwards [f] with i h; exact h.loc) bound
  simp only [job] at rd
  exact ((p.congr k .refl).of_read rd).val

end Masking

namespace Port
open Masking

variable {I : Type} [Fintype I] [Finite L] {F : Reel ι K L} {P : Page} {x : L → K}

lemma mask_force (A : Port z F) (live : z.Live F)
    {U : Cell} {M : ι → Mask Plane I} (held : z.Holds F (locs c) x)
    (dvd : ∀ᶠ i in z.ul, Reel.pull x (obs z c P M) i ∣ F i)
    (bound : ∀ᶠ i in z.ul, ∀ q ∈ U, b ≤ (M i).profile q) :
    Deep b ((A.band c).pr.proj P U (A.eval c x)) := by
  simpa using A.force live held dvd (enforces bound)

lemma mask_range {l : Lens ι K} {M : Mask Plane I}
    (A : Port l.toZoom F)
    (good : l.Good F) (held : l.Holds F (locs c) x)
    (deep : ∀ i, Deep b (x i))
    (proper : M.Proper)
    (finite : Integrable (fun q => max (M.profile q - b) 0) Lam)
    {g : Plane → ℝ} (hg : Integrable g Lam)
    (bound : ∀ᵐ q ∂Lam, 0 ≤ g q ∧
      (A.band c).DeepAt P q (M.profile q - g q) (A.eval c x)) :
    l.Range F (Reel.pull x (obs l.toZoom c P fun _ => M)) 0 (∫ q, g q ∂Lam) := by
  refine range_offer good ?_
  intro τ _
  let j := job (τ.feed x) c P (fun _ => M)
  have hp : j.proper := .of_forall fun _ => proper
  obtain ⟨_,f⟩ := j.any_fits ⊥
  refine ⟨_,_,logs f,f.bill hp,?_⟩
  have ch : Cheap ⊥ (locs j.c) b j.x := by
    simp only [j,job,τ.feed_beam]
    exact τ.cheap held deep
  refine Job.upper_germ hp M.continuous_profile.measurable
    (.of_forall fun _ _ => le_rfl) ch finite hg ?_ _ f
  simp only [j,job]
  filter_upwards [bound] with q h
  refine ⟨h.1,A.germ_feed good.live held (Render.atom id) ?_⟩
  simpa using h.2

end Port

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
