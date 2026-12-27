module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Core

/-!
# Generic algebras: transport and evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open Arena
variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι}
variable {A : Arena K z} {c c' : ι → Base}

namespace Core

private def line (D : Core A c) (E : Core A c') (d : Base) (h : ℝ) : Set (D.X × E.X) :=
  {p | ∀ᶠ s in A.gen, ∃ u, D.Holds s p.1 u ∧ E.Holds s p.2 u ∧
    Weight s.w c default (Base.plane d) h u}

variable {D : Core A c} {E : Core A c'} {d : Base}

private lemma line_loss (eq : ∀ᶠ i in z.ul, c' i = c i + d)
    {p : D.X × E.X} {h b} (l : p ∈ closure (line D E d h)) :
    Deep b p.1 → Deep (b-h) p.2 := by
  have le : ‖p.2‖ * Real.exp (-h) ≤ ‖p.1‖ := by
    apply closure_minimal
      (t := {q : D.X × E.X | ‖q.2‖ * Real.exp (-h) ≤ ‖q.1‖})
      _ (isClosed_le (by fun_prop) (by fun_prop)) l
    intro q m
    apply Filtration.via (norm_nonneg _)
    intro a n
    have r : Deep (a-h) q.2 := by
      apply E.reflect
      filter_upwards [m] with s ⟨u,x,y,w⟩ using ⟨u,y,w.base_loss eq (x.val n)⟩
    apply le_trans (mul_le_mul_of_nonneg_right r.norm_le (Real.exp_pos _).le)
    rw [←Real.exp_add,show -(a-h) + -h = -a by ring]
  intro dp
  unfold Deep
  rw [← mul_le_mul_iff_of_pos_right (Real.exp_pos (-h)),← Real.exp_add]
  convert le.trans dp.norm_le using 3
  ring

private lemma line_mul {a b : D.X × E.X} {h k}
    (l : a ∈ closure (line D E d h)) (m : b ∈ closure (line D E d k)) :
    a*b ∈ closure (line D E d (h+k)) := by
  apply map_mem_closure₂ (f := (· * ·)) continuous_mul l m
  intro _ l _ m
  simp only [line,_root_.Set.mem_ofPred]
  filter_upwards [l,m] with _ ⟨_,x,y,p⟩ ⟨_,g,j,q⟩
    using ⟨_,x.mul g, y.mul j,p.mul q⟩

private def lineShuttle (D : Core A c) (E : Core A c')
    (eq : ∀ᶠ i in z.ul, c' i = c i + d) :
    Shuttle D.band E.band where
  Rel h x y := (x,y) ∈ closure (line D E d h)
  closed _ := isClosed_closure
  mono l k := by
    refine closure_mono ?_ l
    intro _ m
    unfold line; erw [_root_.Set.mem_ofPred]
    filter_upwards [m] with _ ⟨_,x,y,p⟩ using ⟨_,x,y,p.mono k⟩
  zero _ := subset_closure (by unfold line; erw [_root_.Set.mem_ofPred]; exact .of_forall fun s => ⟨_,D.zero s,E.zero s,.zero⟩)
  one := subset_closure (by unfold line; erw [_root_.Set.mem_ofPred]; exact .of_forall fun s => ⟨_,D.holds_one s,E.holds_one s,.one⟩)
  add l m := by
    refine map_mem_closure₂ (f := ((· + ·) : D.X × E.X → _ → _)) continuous_add l m ?_
    intro _ l _ m
    simp only [line,_root_.Set.mem_ofPred]
    filter_upwards [l,m] with _ ⟨_,x,y,p⟩ ⟨_,g,j,q⟩
      using ⟨_,x.add g, y.add j,p.add q⟩
  mul l m := line_mul l m
  loss l := line_loss eq l
  smul k {h x y} l := by
    rw [Algebra.smul_def,Algebra.smul_def]
    have m : (algebraMap K D.X k,algebraMap K E.X k) ∈ line D E d 0 :=
      by simp only [line,_root_.Set.mem_ofPred]; exact .of_forall fun s => ⟨_,D.scalar s k,E.scalar s k,.scalar k⟩
    have := line_mul (subset_closure m) l
    rw [zero_add] at this
    exact this

lemma shuttle (D : Core A c) (E : Core A c')
    (eq : ∀ᶠ i in z.ul, c' i = c i + d) :
    ∃ g : Shuttle D.band E.band, ∀ {x : D.X} {y : E.X} (P : Page) (U : Cell) (h : ℝ),
      (∀ᶠ s in A.gen, ∃ u, D.Holds s x u ∧ E.Holds s y u) →
      (∀ q ∈ U, ⟪Base.plane d,q⟫ ≤ h) →
      g.Rel h (D.proj P U x) (E.proj P U y) := by
  refine ⟨D.lineShuttle E eq,?_⟩
  intro x y P U h common l
  change (_,_) ∈ closure (line D E d h)
  apply subset_closure
  intro s _ f
  obtain ⟨_,p,u,j,k⟩ := Arena.peel common s f
  obtain ⟨_,v,r,m⟩ := split P U f j.bounded
  refine ⟨_,p.trans r,?_⟩
  intro w a
  have hu := D.more j (r.le.trans a)
  have hv := E.more k (r.le.trans a)
  have pi := m.mono a
  have dx := hu.part pi.part
  exact ⟨v,dx,hv.part (pi.shift eq).part,(pi.weight dx.bounded l).base_page⟩


lemma with_eval {R : Type} [CommRing R] [Algebra K R]
    (f : ∀ j, R →ₐ[K] Run (A.view j))
    (bound : ∀ r, ∃ b, ∀ j, Val (A.seed j) c b (f j r)) :
    ∃ (D : Core A c) (e : R →ₐ[K] D.band),
      ∀ s r, D.Holds s (e r) (f s.j r) := by
  let F : Focus A c R := ⟨fun j => f j,bound⟩
  obtain ⟨D,k⟩ := F.exists_core
  change ∀ r, ∃ x, ∀ s, D.Holds s x (f s.j r) at k
  choose e h using k
  refine ⟨D, {
    toFun := e
    map_one' := eq (.of_forall fun s => ⟨_, h _ _,by rw [map_one]; exact D.holds_one s⟩)
    map_zero' := eq (.of_forall fun s => ⟨_,h _ _,by rw [map_zero]; exact D.zero s⟩)
    map_add' := fun a b => eq (.of_forall fun s =>
      ⟨_,h (a+b) s,by rw [map_add]; exact (h a s).add (h b s)⟩)
    map_mul' := fun a b => eq (.of_forall fun s =>
      ⟨_,h (a*b) s,by rw [map_mul]; exact (h a s).mul (h b s)⟩)
    commutes' := fun k => eq (.of_forall fun s =>
      ⟨_,h (algebraMap _ _ k) s,by rw [AlgHom.commutes]; exact D.scalar s k⟩) }, fun s r => h r s⟩

lemma realize {α : Type} {s : A.State} {f : α → D.band} {u : α → s.R}
    (hu : ∀ i, D.Holds s (f i) (u i))
    {t : Word K α} {x} (h : Render s.w c u t x) :
    D.Holds s (t.eval D.band f) x := by
  induction t generalizing x with
  | atom =>
    rw [Render] at h; rw [Word.eval]; exact (hu _).like h.symm
  | const =>
    rw [Render] at h; rw [Word.eval]; exact (D.scalar ..).like h.symm
  | add _ _ a b =>
    rw [Render] at h; rw [Word.eval]
    rcases h with ⟨_,_,g,k,rfl⟩
    exact (a g).add (b k)
  | mul _ _ a b =>
    rw [Render] at h; rw [Word.eval]
    rcases h with ⟨_,_,g,k,rfl⟩
    exact (a g).mul (b k)
  | proj _ _ _ a =>
    rw [Render] at h; rw [Word.eval]
    rcases h with ⟨_,g,p⟩
    exact (a g).part p

lemma deep_iff {α : Type} {f : α → D.band}
    (u : ∀ j, α → Run (A.view j)) (hu : ∀ s i, D.Holds s (f i) (u s.j i))
    (t : Word K α) (b) :
    Deep b (t.eval D.band f) ↔
      ∀ (s : A.State) x, Render s.w c (u s.j) t x → Val s.w c b x := by
  refine ⟨fun h s x r => (realize (hu s) r).val h,fun k => D.reflect ?_⟩
  intro s _ g
  obtain ⟨w,p,x,h⟩ := Render.exists_peel g (fun i => (hu s i).bounded) t
  exact ⟨w,p,fun _ l =>
    ⟨x,realize (hu _) (h.mono l),k (s.up (p.le.trans l)) _ (h.mono l)⟩⟩

end Core

section Singleton

variable {v : View K z} {w : World v}

/-- Models for a single starting world. Used for multi-step realizations on digits (Blot). -/
structure Theater (w : World v) where
  band : (ι → Base) → BandAlg K
  eval (c : ι → Base) : bounded w c →ₐ[K] band c
  deep_iff (c : ι → Base) {α : Type} (u : α → bounded w c) (t : Word K α) b :
    Deep b (t.eval (band c) (fun i => eval c (u i))) ↔
      ∀ r x, w ≤ r → Render r c (fun i => (u i).val) t x → Val r c b x
  transport {c c' : ι → Base} {d : Base} (eq : ∀ᶠ i in z.ul, c' i = c i + d) :
    ∃ s : Shuttle (band c) (band c'),
      ∀ (x : bounded w c) (y : bounded w c') (_ : x.val = y.val)
        (P : Page) (U : Cell) (h : ℝ) (_ : ∀ q ∈ U, ⟪Base.plane d,q⟫ ≤ h),
        s.Rel h
          ((band c).pr.proj P U (eval c x))
          ((band c').pr.proj P U (eval c' y))

lemma World.Sound.theater (ok : w.Sound) : Nonempty (Theater w) := by
  let A : Arena K z := ⟨PUnit,fun _ => v,fun _ => w,⟨.unit,ok⟩⟩
  have ub (c) (x : bounded w c) : ∃ b, ∀ _ : A.J, Val w c b x.val := by
    obtain ⟨_,h⟩ := x.property
    exact ⟨_,fun _ => h⟩
  choose D e he using fun c => Core.with_eval (A := A) (c := c)
    (fun _ => (bounded w c).val) (ub c)
  refine ⟨⟨fun c => (D c).band,e,?_,?_⟩⟩
  · intro c α u t b
    rw [Core.deep_iff (fun _ i => (u i).val) (fun s i => he c s (u i))]
    exact ⟨fun h r x l => h ⟨.unit,r,l⟩ x,fun h s x => h _ x s.ok⟩
  · intro c c' d eq
    obtain ⟨s,h⟩ := (D c).shuttle (D c') eq
    refine ⟨s,fun x y l P U h' k => h P U h' (.of_forall fun r => ?_) k⟩
    exact ⟨_,he c r x,(he c' r y).congr (.of_forall fun i => congrFun l.symm i)⟩

namespace Theater
variable (T : Theater w) {x : bounded w c} {b : ℝ} {P : Page} {q : Plane}

lemma deep (v : Val w c b x.val) : Deep b (T.eval c x) := by
  rw [← Word.eval_atom _ (T.eval c)]
  refine (T.deep_iff c id (.atom x) b).mpr ?_
  intro _ _ l h
  rw [Render] at h
  exact h.symm.val (v.mono l)

lemma germ
    (depth : ∀ e < b, ∃ V : Cell, q ∈ V ∧
      Deep e ((T.band c).pr.proj P V (T.eval c x))) : OpenAt w c P x.val q b := by
  intro d l
  obtain ⟨e,g,h⟩ := exists_between l
  obtain ⟨V,m,k⟩ := depth e h
  refine ⟨V,m,window_of_piece x.property g (fun _ _ l p => ?_)⟩
  exact (T.deep_iff c id (.proj P V (.atom x)) e).mp
    (by simpa) _ _ l ((Render.atom x).proj p.part)

end Theater
end Singleton

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
