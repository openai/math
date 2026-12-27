module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Listener

/-!
# Outer listener algebras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open Arena
variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι}
variable {L D : Type}

/-- Pullback of the label factor, in an arbitrary larger context. -/
structure Trial (z : Zoom ι) (F : Reel ι K L) where
  v : View K z
  r (i : ι) : (v.s i).L → L
  dvd : ∀ᶠ i in z.ul, Factor.pull (r i) (F i) ∣ (v.s i).bg

/-- Interpretation of a label map. -/
def beam {v : View K z} (r : ∀ i, (v.s i).L → L) : (L → K) →ₐ[K] Run v :=
  (sym v).comp (AlgHom.pi fun i => AlgHom.pi fun l => Pi.evalAlgHom K _ (r i l))

@[simp] lemma beam_apply {v : View K z} (r : ∀ i, (v.s i).L → L) (x : L → K) (i) :
    beam (v := v) r x i = Signal.C (fun l => x (r i l)) := rfl

namespace Trial

variable {F : Reel ι K L}

def lamp (τ : Trial z F) : (L → K) →ₐ[K] Run τ.v := beam τ.r

lemma holds (τ : Trial z F) {p s} (h : z.Holds F p (s : L → D)) :
    ∀ᶠ i in z.ul, (τ.v.s i).bg.Holds (p i) (fun l => s (τ.r i l)) := by
  filter_upwards [h,τ.dvd] with _ h d using (h.pull _).dvd d

lemma cheap (τ : Trial z F) {w : World τ.v} {p} {x : L → K} {b}
    (h : z.Holds F p x) (dp : ∀ l, Deep b (x l)) :
    Cheap w p b (τ.lamp x) :=
  .held (a := fun i l => x (τ.r i l)) (τ.holds h) (.of_forall fun _ _ => dp _)

def initial [Finite L] (z : Zoom ι) (F : Reel ι K L) (p : ι → Flat.TF Point K)
    (ok : ∀ᶠ i in z.ul, LocalTF (z.t i) (p i)) : Trial z F :=
  ⟨⟨fun i => { L := L, p := p i, bg := F i },ok⟩,fun _ => id,
    .of_forall fun i => by rw [Factor.pull_id]⟩

end Trial

lemma ev_choose {α : Type*} {p : ι → α → Prop} {f : Filter ι} [f.NeBot]
    (h : ∀ᶠ i in f, ∃ a, p i a) : ∃ r : ι → α, ∀ᶠ i in f, p i (r i) := by
  obtain ⟨_,a,_⟩ := h.exists
  have : Nonempty α := ⟨a⟩
  obtain ⟨_,m,k⟩ := eventually_iff_exists_mem.mp h
  choose! r hr using k
  exact ⟨r,eventually_iff_exists_mem.mpr ⟨_,m,hr⟩⟩

lemma finite_deep [Finite L] (x : L → K) : ∃ b, ∀ i, Deep b (x i) := by
  choose b db using fun i => Deep.exists_deep (x i)
  obtain ⟨d,le⟩ := (Set.finite_range b).bddBelow
  exact ⟨d,fun i => (db i).mono (le ⟨_,rfl⟩)⟩

lemma Trial.bounded [Finite L] {F : Reel ι K L} (τ : Trial z F)
    {w : World τ.v} {x : L → K} {c} (h : z.Holds F (locs c) x) :
    Bounded w c (τ.lamp x) := by
  obtain ⟨_,d⟩ := finite_deep x
  exact (τ.cheap h d).val.bounded

private lemma coarse (F : Factor Point K L) (p : Point) :
    ∃ r : L → L, F.Holds p r ∧ ∀ x : L → K, F.Holds p x → ∀ l, x (r l) = x l := by
  let key (l : L) (x : {x : L → K // F.Holds p x}) := x.val l
  choose f h using fun t : Set.range key => t.property
  refine ⟨fun l => f ⟨key l,_,rfl⟩,fun _ _ e => congrArg f
    (Subtype.ext (funext fun x => x.property e)),?_⟩
  intro x hx l
  exact congrFun (h ⟨key l,_,rfl⟩) ⟨x,hx⟩

variable [Finite L]

/-- Outer semantics of label observations.

Made total using a dummy algebra for non-live context reels.
-/
structure Port (z : Zoom ι) (F : Reel ι K L) where
  band : (ι → Base) → BandAlg K
  eval (c) : Listener L (band c)
  deep_iff {α : Type} {c} (live : z.Live F) (u : α → L → K)
      (held : ∀ i, z.Holds F (locs c) (u i)) (t : Word K α) b :
    Deep b (t.eval (band c) (fun i => eval c (u i))) ↔
      ∀ (τ : Trial z F) (w : World τ.v) x,
        Render w c (fun i => τ.lamp (u i)) t x → Val w c b x
  transport {c c'} {d : Base} (live : z.Live F) (eq : ∀ᶠ i in z.ul, c' i = c i + d) :
    ∃ s : Shuttle (band c) (band c'),
      ∀ {x : L → K} (_ : z.Holds F (locs c) x) (_ : z.Holds F (locs c') x)
        (P : Page) {U : Cell} {h : ℝ} (_ : ∀ q ∈ U, ⟪Base.plane d,q⟫ ≤ h),
        s.Rel h ((band c).pr.proj P U (eval c x)) ((band c').pr.proj P U (eval c' x))

namespace Port

variable {F : Reel ι K L}

private lemma exists_live (live : z.Live F) : Nonempty (Port z F) := by
  have anchor : ∃ τ : Trial z F, (⊥ : World τ.v).Sound := by
    obtain ⟨p,h⟩ := ev_choose live
    refine ⟨Trial.initial _ _ p (h.mono fun _ => And.left),?_⟩
    filter_upwards [h] with i hi
    rw [World.bot_joint]
    exact hi.2
  let A : Arena K z := ⟨Trial z F, Trial.v, fun _ => ⊥,anchor⟩
  have one (c : ι → Base) :
      ∃ (D : Core A c) (e : Listener L D.band), ∀ s x,
        z.Holds F (locs c) x → D.Holds s (e x) (Trial.lamp s.j x) := by
    choose r hr k using fun i => coarse (F i) (locs c i)
    let a (τ : Trial z F) : (L → K) →ₐ[K] Run τ.v := beam (fun i l => r i (τ.r i l))
    have bnd (x) : ∃ b, ∀ τ, Val (A.seed τ) c b (a τ x) := by
      obtain ⟨b,g⟩ := finite_deep x
      refine ⟨b,?_⟩
      intro (τ : Trial z F)
      refine (Cheap.held (a := fun i l => x (r i (τ.r i l))) ?_
        (.of_forall fun _ _ => g _)).val
      filter_upwards [τ.dvd] with i d l m h
      exact congrArg x (((hr i).pull _).dvd d h)
    obtain ⟨D,e,h⟩ := Core.with_eval (A := A) (c := c) a bnd
    refine ⟨D, Listener.ofFinite e,fun s x hx => ?_⟩
    apply (h s x).congr
    let τ : Trial z F := s.j
    filter_upwards [hx] with i hi
    exact congrArg Signal.C (funext fun l => k i _ hi (τ.r i l))
  choose core e h using one
  refine ⟨⟨fun c => (core c).band, e, ?_, ?_⟩⟩
  · intro α c _ u held t b
    rw [Core.deep_iff (fun τ i => Trial.lamp τ (u i)) (fun s i => h c s _ (held i))]
    exact ⟨fun k τ w => k ⟨τ,w,bot_le⟩,fun k s => k s.j s.w⟩
  · intro c c' d _ eq
    obtain ⟨s,l⟩ := (core c).shuttle (core c') eq
    exact ⟨s,fun {x} held held' P {U b} bd =>
      l P U b (.of_forall fun z => ⟨_,h c z x held,h c' z x held'⟩) bd⟩

private lemma dummy [IsUltrametricDist K] [CompleteSpace K] [Nonempty L] :
    ∃ D : BandAlg K, Nonempty (Listener L D) := by
  classical
  let m (U : Cell) : K →+ K := if 0 ∈ U then AddMonoidHom.id K else 0
  have prism : ∃ p : Prism K, ∀ P U, p.proj P U = m U := by
    refine ⟨⟨fun _ U => m U,?_,?_,?_,?_,?_⟩,fun _ _ => rfl⟩
    · simp [m]
    · intro P U V x
      by_cases u : 0 ∈ U <;> by_cases v : 0 ∈ V <;> simp [m,u,v]
    · intro P S J t V h x
      by_cases z : 0 ∈ S
      · obtain ⟨i,mi,u⟩ := h.exists_mem_zero z
        rw [Finset.sum_eq_single_of_mem i mi]
        · simp [m,z,u]
        intro j mj n
        have : 0 ∉ V j := fun v => Cell.disjoint_iff.mp (h.disjoint mj mi n) v u
        simp [m,this]
      · rw [Finset.sum_eq_zero]
        · simp [m,z]
        intro j mj
        have : 0 ∉ V j := fun v => z (h.le mj v)
        simp [m,this]
    · intro P U J s V x hx nz
      have u : 0 ∈ U := by by_contra n; simp [m,n] at nz
      refine ⟨fun _ => 0, ?_,by simpa⟩
      intro i mi
      by_contra n
      have : x i = 0 := by rw [← hx i mi]; simp [m,n]
      exact nz (by rw [Finset.prod_eq_zero mi this,map_zero])
    · intro P Q d e _ b x
      by_cases l : b = 0
      · simp [l,m]
      by_cases h : 0 < b <;> simp [m, Cell.mem_cut l,h]
  obtain ⟨p,mp⟩ := prism
  have le P U x : ‖p.proj P U x‖ ≤ ‖x‖ := by
    by_cases h : 0 ∈ U <;> simp [mp,m,h]
  have sc P U (r : K) x : p.proj P U (r • x) = r • p.proj P U x := by
    by_cases h : 0 ∈ U <;> simp [mp,m,h]
  let D : BandAlg K := { carrier := K, norm_pow := norm_pow, pr := p,
                            proj_norm_le := le, proj_smul := sc }
  exact ⟨D,⟨Listener.ofFinite (Pi.evalAlgHom K _ (Classical.ofNonempty : L))⟩⟩

theorem inhabited_port [Nonempty L] [IsUltrametricDist K] [CompleteSpace K] :
    Nonempty (Port z F) := by
  by_cases v : z.Live F
  · exact exists_live v
  obtain ⟨D,⟨e⟩⟩ := dummy (K := K) (L := L)
  exact ⟨⟨fun _ => D,fun _ => e,fun n => (v n).elim,fun n => (v n).elim⟩⟩

variable (M : Port z F) {c : ι → Base} {P : Page} {U : Cell} {b : ℝ}

lemma word (live : z.Live F) {s : L → D} (held : z.Holds F (locs c) s)
    (t : TestWord K D) :
    Deep b (((M.eval c).comp s).hear t) ↔
      ∀ (τ : Trial z F) (w : World τ.v) x,
        Render w c (fun i => τ.lamp (i ∘ s)) t x → Val w c b x :=
  M.deep_iff live (fun i => i ∘ s) (fun _ => held.comp _) t b

lemma proj_atom (live : z.Live F) {x : L → K} (held : z.Holds F (locs c) x)
    (read : ∀ (τ : Trial z F) (w : World τ.v),
      Read w c P U (τ.lamp x) (fun _ => b)) :
    Deep b ((M.band c).pr.proj P U (M.eval c x)) := by
  have h := (M.deep_iff live (fun _ : Unit => x) (fun _ => held) (.proj P U (.atom ())) b)
  simp only [Word.eval] at h
  refine h.mpr ?_
  intro τ w y r
  rw [Render] at r
  obtain ⟨_,l,p⟩ := r
  rw [Render] at l
  exact ((p.congr l .refl).of_read (read τ w)).val

lemma displaced (live : z.Live F) {x : L → K} (held : z.Holds F (locs c) x)
    {d : ι → Plane} (also : z.Holds F (fun i => place c P i (d i)) x)
    (deep : ∀ l, Deep b (x l)) {a}
    (l : ∀ᶠ i in z.ul, ∀ q ∈ U, a ≤ b + ⟪d i,q⟫) :
    Deep a ((M.band c).pr.proj P U (M.eval c x)) :=
  M.proj_atom live held fun τ _ => (τ.cheap also deep).read_var l

lemma germ {α : Type} (live : z.Live F) {u : α → L → K}
    (held : ∀ i, z.Holds F (locs c) (u i)) {t : Word K α}
    {τ : Trial z F} {w : World τ.v} {x : Run τ.v} {q : Plane}
    (r : Render w c (fun i => τ.lamp (u i)) t x)
    (deep : (M.band c).DeepAt P q b (t.eval (M.band c) (fun i => M.eval c (u i)))) :
    OpenAt w c P x q b := by
  intro a l
  obtain ⟨d,ad,db⟩ := exists_between l
  obtain ⟨U,m,g⟩ := deep _ db
  refine ⟨U,m,window_of_piece (r.bounded fun i => τ.bounded (held i)) ad ?_⟩
  intro v y le p
  exact (M.deep_iff live u held (.proj P U t) d).mp (by simpa) τ v y
    ((r.mono le).proj p.part)

end Port

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
