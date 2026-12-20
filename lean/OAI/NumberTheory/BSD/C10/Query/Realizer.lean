module
public import OAI.NumberTheory.BSD.C10.Query.Queryable
import OAI.NumberTheory.BSD.C10.Query.Grade
import OAI.NumberTheory.BSD.C10.DSL.Spectator
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Grid.Complete
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.External.Basic
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

set_option autoImplicit false
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10.Actual.Realizer

open Query C09

private theorem grade_lim {α : Type} {l : Filter α}
    {x y X Y z : α → ℝ} {a b : ℝ}
    (hx : Tendsto X l (𝓝 a)) (hy : Tendsto Y l (𝓝 b))
    (hz : Tendsto z l (𝓝 (a + b)))
    (hx' : x ≤ X) (hy' : y ≤ Y) (h : ∀ i, z i ≤ x i + y i) :
    Tendsto x l (𝓝 a) ∧ Tendsto y l (𝓝 b) := by
  have h1 := hz.sub hx
  have h2 := hz.sub hy
  rw [add_sub_cancel_left] at h1
  rw [add_sub_cancel_right] at h2
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le h2 hx
    (fun i => by linarith [h i, hy' i]) hx',
    tendsto_of_tendsto_of_tendsto_of_le_of_le h1 hy
    (fun i => by linarith [h i, hx' i]) hy'⟩

variable {G : PhaseGroup} {D : Deck G} {A : Actual D}
  {c d : Cfg} {E F : A.P.External}
  {U : (A.engine.sec c ⊗ₓ E).Cut}
  {V : (A.engine.sec d ⊗ₓ F).Cut}
  {q : Shot.At c.A} {p : Shot.At d.A} {m : ℝ}

section

variable (R : A.Realizer c U) (q : Shot.At c.A)

abbrev run (i : Ind) := R.cut i (q.waves i)

theorem length_le (i) : len (R.run q i) ≤ len (U.fin i) :=
  (len_mono (R.le_target i _)).trans_eq (D.A.nG.len_cut _)

theorem close_iff :
    R.Close q ↔ Tendsto (fun i => len (R.run q i)) indFilter (𝓝 (len U.lim)) := by
  have ht := A.ultra.tendsto_len_one U.link
  unfold Close
  simp only [dist_rank_of_le (R.le_target _ _), AddFun.len_cut]
  constructor
  · intro h
    simpa using ht.sub h
  · intro h
    simpa using ht.sub h

abbrev deg (M : Ind → ℝ) (i : Ind) :=
  ((A.mold c i (q.waves i) (M i)).cyl (E.fin i)).d (R.run q i)

/-- Success property along an orthogonal query. -/
structure Flat (m : ℝ) : Prop where
  close : R.Close q
  zero {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * m))) :
    Tendsto (R.deg q M) indFilter (𝓝 0)

end

section

variable (A c E)

def bot : A.Realizer c (E := E) ⊥ where
  cut _ _ := ⊥
  code _ _ := D.code_bot (D.A.nb_neutral _)
  le_target _ _ := bot_le
  le_impose _ _ := bot_le
  tendsto _ := by simpa using tendsto_const_nhds

theorem bot_flat : (bot A c E).Flat q m := by
  constructor
  · rw [close_iff]; simp [run, bot]
  · intro M _
    unfold deg
    simp [run, bot, Mold.d_bot]

variable [A.Full] [ArenaAPI] [SectionAPI]

def top : A.Realizer c (E := E) ⊤ where
  cut i u := A.impose c i u ⊗ₛ ⊤
  code i u := ((A.good_mold c i u 0).cyl _)
  le_target _ _ := by simp
  le_impose _ _ := le_rfl
  tendsto i := by
    let Y := D.A.nG.obj (E.fin i)
    let X := D.A.nG.obj (A.secFin c i)
    have h : Continuous (fun x : X.Cut => x ⊗ₛ (⊤ : Y.Cut)) :=
      Cut.continuous_tens continuous_id continuous_const
    simpa using! h.continuousAt.tendsto.comp (A.impose_tendsto c i)

theorem top_flat [Mold.Laws] {y} (h : Orthogonal c q.col y m) :
    (top A c E).Flat q m := by
  constructor
  · rw [close_iff, Transport.External.Cut.top_lim, len_top,
      Transport.External.tens_lim, TensorVol.vol_tens]
    refine ((A.orthogonal_moment h).1.mul (A.ultra.tendsto_vol_one E.link)).congr fun i => ?_
    exact (Mold.len_cyl (A.mold c i (q.waves i) 0) _).symm
  · intro M hM
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ =>
      Mold.abs_d_le_mom _ ((A.good_mold ..).cyl _).good)
      (A.cyl_moment_zero h hM E)

end

section

open Transport.External in
private theorem meet_target (f : A.engine.sec c ⊗ₓ E ⟶ₓ A.engine.sec d ⊗ₓ F) (i) :
    D.A.nG.cut ((U ⊓ f.comap V).fin i) =
    D.A.nG.cut (U.fin i) ⊓ (D.A.nG.map (f.fin i)).comap (D.A.nG.cut (V.fin i)) := by
  rw [Cut.inf_fin, Hom.comap_fin, AddFun.cut_inf, AddFun.cut_comap]

open Transport.External in
private theorem join_target (f : A.engine.sec c ⊗ₓ E ⟶ₓ A.engine.sec d ⊗ₓ F) (i) :
    D.A.nG.cut ((f.map U ⊔ V).fin i) =
    (D.A.nG.map (f.fin i)).map (D.A.nG.cut (U.fin i)) ⊔ D.A.nG.cut (V.fin i) := by
  rw [Cut.sup_fin, Hom.map_fin, AddFun.cut_sup, AddFun.cut_map]

variable (R : A.Realizer c U) (S : A.Realizer d V)
  (k : c.A ≃ d.A) (f : A.engine.sec c ⊗ₓ E ⟶ₓ A.engine.sec d ⊗ₓ F)

def Allows : Prop :=
  ∀ i u, (D.A.nG.map (f.fin i)).map (A.impose c i (u ∘ k) ⊗ₛ ⊤)
    ≤ A.impose d i u ⊗ₛ ⊤

def meet : A.Realizer c (U ⊓ f.comap V) where
  cut i u := R.cut i u ⊓ (D.A.nG.map (f.fin i)).comap (S.cut i (u ∘ k.symm))
  code _ _ := D.code_inf (R.code ..)
    (D.code_comap (D.A.nbMap _) (S.code ..) (D.A.nb_neutral _))
  le_target _ _ := by
    rw [meet_target]
    exact inf_le_inf (R.le_target ..) (Hom.comap_mono _ (S.le_target ..))
  le_impose _ _ := inf_le_of_left_le (R.le_impose ..)
  tendsto i := by
    rw [meet_target]
    exact (R.tendsto i).inf_nhds ((Hom.continuous_comap _).continuousAt.tendsto.comp
      ((S.tendsto i).comp (tendsto_massFilter_comp _)))

variable {k f}

def join (h : Allows k f) : A.Realizer d (f.map U ⊔ V) where
  cut i u := (D.A.nG.map (f.fin i)).map (R.cut i (u ∘ k)) ⊔ S.cut i u
  code _ _ := D.code_sup
    (D.code_map (D.A.nbMap _) (R.code ..) (D.A.nb_neutral _)) (S.code ..)
  le_target _ _ := by
    rw [join_target]
    exact sup_le_sup (Hom.map_mono _ (R.le_target ..)) (S.le_target ..)
  le_impose _ _ :=
    sup_le ((Hom.map_mono _ (R.le_impose ..)).trans (h _ _)) (S.le_impose ..)
  tendsto i := by
    rw [join_target]
    exact ((Hom.continuous_map _).continuousAt.tendsto.comp
      ((R.tendsto i).comp (tendsto_massFilter_comp _))).sup_nhds (S.tendsto i)

variable (hw : ∀ i, p.waves i ∘ k = q.waves i)

include hw

theorem run_meet (f : A.engine.sec c ⊗ₓ E ⟶ₓ A.engine.sec d ⊗ₓ F) (i) :
    (R.meet S k f).run q i =
      R.run q i ⊓ (D.A.nG.map (f.fin i)).comap (S.run p i) := by
  have h : q.waves i ∘ k.symm = p.waves i := by
    rw [← hw]; ext1; simp
  simp only [run, meet, h]

theorem run_join (h : Allows k f) (i) :
    (R.join S h).run p i =
      (D.A.nG.map (f.fin i)).map (R.run q i) ⊔ S.run p i := by
  simp only [run, join, hw]

variable {R S}

theorem close_grade (h : Allows k f) (hR : R.Close q) (hS : S.Close p) :
    (R.meet S k f).Close q ∧ (R.join S h).Close p := by
  rw [close_iff] at hR hS
  rw [close_iff, close_iff]
  have hz := hR.add hS
  rw [← f.lim.len_grade U.lim V.lim] at hz
  refine grade_lim (A.ultra.tendsto_len_one (U ⊓ f.comap V).link)
    (A.ultra.tendsto_len_one (f.map U ⊔ V).link) hz
    ((R.meet S k f).length_le q) ((R.join S h).length_le p) fun i => ?_
  rw [R.run_meet S hw, R.run_join S hw]
  exact (Hom.len_grade ..).ge

variable [A.Full] [ArenaAPI] [SectionAPI] [Mold.Laws]

omit hw [Mold.Laws] in
theorem deg_le (R : A.Realizer c U) (q) (M) (i) :
    R.deg q M i ≤ ((A.mold c i (q.waves i) (M i)).cyl (E.fin i)).mom :=
  (Mold.d_le _ (R.code ..).good (R.le_impose ..)).trans
    (Mold.W_le_mom _ ((A.good_mold ..).cyl _).good)

theorem flat_grade (h : Allows k f)
    {y z} (hc : Orthogonal c q.col y m) (hd : Orthogonal d p.col z m)
    (hR : R.Flat q m) (hS : S.Flat p m) :
    (R.meet S k f).Flat q m ∧ (R.join S h).Flat p m := by
  have both {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * m))) :
      Tendsto ((R.meet S k f).deg q M) indFilter (𝓝 0) ∧
      Tendsto ((R.join S h).deg p M) indFilter (𝓝 0) := by
    refine grade_lim (A.cyl_moment_zero hc hM E) (A.cyl_moment_zero hd hM F)
      ((hR.zero hM).add (hS.zero hM)) ((R.meet S k f).deg_le q M)
      ((R.join S h).deg_le p M) (fun i => ?_)
    unfold deg
    rw [R.run_meet S hw, R.run_join S hw]
    refine Mold.d_grade _ _ _ ?_ (R.code ..).good (S.code ..).good
    simp only [Mold.cyl_shift, mold_shift, ← hw, waveCost, Function.comp_apply]
    rw [k.sum_comp (fun j => (p.waves i j).comass)]
  obtain ⟨a,b⟩ := close_grade hw h hR.close hS.close
  exact ⟨⟨a, fun h => (both h).1⟩, ⟨b, fun h => (both h).2⟩⟩

end

section cyl

variable {X Y : D.A.N.Obj} (Z : D.A.N.Obj)

/-- Generic incR. -/
def extend (u : (D.A.nG.obj (X ⊗ₒ Y)).Cut) :
    (D.A.nG.obj (X ⊗ₒ Y ⊗ₒ Z)).Cut :=
  (D.A.nG.map (X.assoc Y Z).hom).map (u ⊗ₛ ⊤)

theorem code_extend {u} (h : D.Code (D.A.nb (X ⊗ₒ Y)) u) :
    D.Code (D.A.nb _) (extend Z u) :=
  D.code_map (D.A.nbMap _) (h.tens (D.code_top (D.A.nb_neutral Z))) (D.A.nb_neutral _)

theorem len_extend (u : (D.A.nG.obj (X ⊗ₒ Y)).Cut) :
    len (extend Z u) = len u * Z.vol :=
  Cut.len_incR (X := D.A.nG.obj X) (Y := D.A.nG.obj Y) (D.A.nG.obj Z) u

theorem extend_continuous : Continuous (extend (X := X) (Y := Y) Z) :=
  (Hom.continuous_map _).comp (Cut.continuous_tens continuous_id continuous_const)

theorem extend_mono : Monotone (extend (X := X) (Y := Y) Z) :=
  fun _ _ h => Hom.map_mono _ (Cut.tens_mono h le_rfl)

theorem extend_tens (u : (D.A.nG.obj X).Cut) :
    extend (Y := Y) Z (u ⊗ₛ ⊤) = u ⊗ₛ ⊤ := by
  have h := Cut.incR_tens (Y := D.A.nG.obj Y) (D.A.nG.obj Z) u ⊤
  rw [Cut.top_tens_top] at h
  exact h

theorem d_extend [Mold.Laws] (M : Mold D X)
    {u} (h : (D.A.nb (X ⊗ₒ Y)).Good u) :
    (M.cyl (Y ⊗ₒ Z)).d (extend Z u) = (M.cyl Y).d u * Z.vol := by
  have e : ((M.cyl Y).cyl Z).via (X.assoc Y Z).hom = M.cyl (Y ⊗ₒ Z) := by
    unfold Mold.cyl
    rw [Mold.via_assoc, Mold.blank_tens_blank]
  rw [← e, extend, Mold.d_via _ (Iso.injective _), Mold.d_cyl _ _ h]

variable (R : A.Realizer c U) (F : A.P.External)

private theorem extend_target (i) :
    D.A.nG.cut ((U.incR F).fin i) =
      extend (F.fin i) (D.A.nG.cut (U.fin i)) := by
  rw [Transport.External.Cut.incR_fin, Cut.incR, AddFun.cut_map, nG_tens, AddFun.cut_top]
  rfl

def cyl : A.Realizer c (U.incR F) where
  cut i u := extend (F.fin i) (R.cut i u)
  code _ _ := code_extend _ (R.code ..)
  le_target _ _ := by
    rw [extend_target]
    exact extend_mono _ (R.le_target ..)
  le_impose _ _ := (extend_mono _ (R.le_impose ..)).trans_eq (extend_tens ..)
  tendsto i := by
    rw [extend_target]
    exact (extend_continuous _).continuousAt.tendsto.comp (R.tendsto i)

theorem deg_cyl [Mold.Laws] (q M i) :
    (R.cyl F).deg q M i = R.deg q M i * (F.fin i).vol :=
  d_extend _ _ (R.code ..).good

variable {R}

theorem Close.cyl (h : R.Close q) : (R.cyl F).Close q := by
  rw [close_iff] at h ⊢
  rw [Transport.External.Cut.incR_lim, Cut.len_incR]
  exact (h.mul (A.ultra.tendsto_vol_one F.link)).congr fun i => (len_extend _ _).symm

theorem Flat.cyl [Mold.Laws] (h : R.Flat q m) : (R.cyl F).Flat q m where
  close := h.close.cyl F
  zero hM := by
    have h := (h.zero hM).mul (A.ultra.tendsto_vol_one F.link)
    rw [zero_mul] at h
    exact h.congr fun i => (R.deg_cyl ..).symm

end cyl

section

variable (A c E)

theorem allows_id :
    Allows (.refl _) (A.engine.sec c ⊗ₓ E).id := by
  intro i u
  rw [Transport.External.id_fin, AddFun.map_id, Hom.id_map]
  exact le_rfl

variable {E}

theorem allows_spectator (f : E ⟶ₓ F) :
    Allows (.refl _) ((A.engine.sec c).id ⊗ₕₓ f) := by
  intro i u
  rw [Transport.External.Hom.tens_fin, Transport.External.id_fin,
    D.A.nG_map_tens, AddFun.map_id, Hom.map_tens, Hom.id_map]
  exact Cut.tens_mono le_rfl le_top

private theorem pass {C : Stage} [C.Tensor] {X Y Z : C.Obj}
    {f : X ⟶ₒ Y ⊗ₒ Z} {U V} (h : f.map U ≤ V ⊗ₛ ⊤) (W : C.Obj) :
    (f.passR W).map (U ⊗ₛ ⊤) ≤ V ⊗ₛ ⊤ := by
  rw [Hom.passR, Hom.comp_map, Hom.comp_map, Hom.map_tens, Hom.id_map]
  refine (Hom.map_mono _ (Hom.map_mono _ (Cut.tens_mono h le_rfl))).trans ?_
  rw [map_assoc_tens, Hom.map_tens, Hom.id_map]
  exact Cut.tens_mono le_rfl le_top

variable {c}

theorem allows_exit [A.Full] [ArenaAPI] {P : Pack palette}
    (f : Face d c P) {k : c.A ≃ d.A} (hk : ∀ j, k (f.anc j) = j)
    (x : Exit P) (E : A.P.External) :
    Allows k (A.engine.exitR f x E) := by
  intro i u
  have h := A.map_impose_le f x i (u ∘ k)
  rw [show (u ∘ k) ∘ f.anc = u by ext1; simp [hk]] at h
  exact pass (Y := D.A.nG.obj (A.secFin d i))
    (Z := D.A.nG.obj ((A.engine.out x).fin i)) h (D.A.nG.obj (E.fin i))

end

/-! ### Formula induction -/

section

variable {s : Cfg}

/-- Can lift this evaluation with Flat for all invisible queries. -/
def Solved (g : s.Hom c) (U : (A.engine.sec c ⊗ₓ E).Cut) : Prop :=
  ∃ R : A.Realizer c U, ∀ {q : Shot.At c.A} {y m}, Invisible g q.col y m → R.Flat q m

private theorem id_map (T : E.Cut) : E.id.map T = T := by
  ext : 1
  simp

private theorem id_comap (T : E.Cut) : E.id.comap T = T := by
  ext : 1
  simp

variable [A.Full] [ArenaAPI] [SectionAPI] [Mold.Laws] {g : s.Hom c}

theorem Solved.grade {V : (A.engine.sec c ⊗ₓ F).Cut}
    {f : A.engine.sec c ⊗ₓ E ⟶ₓ A.engine.sec c ⊗ₓ F} (h : Allows (.refl _) f)
    (hU : Solved g U) (hV : Solved g V) :
    Solved g (U ⊓ f.comap V) ∧ Solved g (f.map U ⊔ V) := by
  obtain ⟨R,hR⟩ := hU
  obtain ⟨S,hS⟩ := hV
  exact ⟨⟨_, fun v => (flat_grade (fun _ => rfl) h v.toOrthogonal v.toOrthogonal
      (hR v) (hS v)).1⟩,
    ⟨_, fun v => (flat_grade (fun _ => rfl) h v.toOrthogonal v.toOrthogonal
      (hR v) (hS v)).2⟩⟩

theorem solved_top : Solved g (⊤ : (A.engine.sec c ⊗ₓ E).Cut) :=
  ⟨_, fun v => top_flat _ _ _ v.toOrthogonal⟩

omit [A.Full] [ArenaAPI] [SectionAPI] [Mold.Laws] in
theorem solved_bot : Solved g (⊥ : (A.engine.sec c ⊗ₓ E).Cut) :=
  ⟨_, fun _ => bot_flat ..⟩

theorem solved {E : A.engine.P.External} {t : Formula.Values A.engine s E} (ht : Formula.Valid t)
    (g : s.Hom c) : Solved g (t c g) := by
  induction ht generalizing c with
  | top => exact solved_top
  | bot => exact solved_bot
  | inf _ _ ih ik =>
    simpa [id_comap] using (Solved.grade (allows_id A c _) (ih g) (ik g)).1
  | sup _ _ ih ik =>
    simpa [id_map] using (Solved.grade (allows_id A c _) (ih g) (ik g)).2
  | map f _ ih =>
    simpa using (Solved.grade (allows_spectator A c f) (ih g) solved_bot).2
  | comap f _ ih =>
    simpa using (Solved.grade (allows_spectator A c f) solved_top (ih g)).1
  | cyl F _ ih =>
    obtain ⟨R,hR⟩ := ih g
    exact ⟨R.cyl F, fun v => (hR v).cyl F⟩
  | @exitMap _ _ _ E f x _ _ h _ ih =>
    obtain ⟨R,hR⟩ := ih (f.pushHom g)
    have a := allows_exit A (f.push g) (k := .refl _) (fun _ => rfl) x E
    rw [h (f.push_sq g)]
    apply (show ∀ T, Solved g (T ⊔ ⊥) → Solved g (E := E ⊗ₓ A.engine.out x) T by simp)
    exact ⟨_, fun v => (flat_grade (fun _ => rfl) a (v.push f).toOrthogonal
      v.toOrthogonal (hR (v.push f)) (bot_flat ..)).2⟩
  | @exitComap _ _ _ E f x _ _ h _ ih =>
    obtain ⟨R,hR⟩ := ih (f.pullHom g)
    have a := allows_exit A (f.pullBack g) (k := .refl _) (fun _ => rfl) x E
    rw [h (f.pull_sq g)]
    apply (show ∀ T, Solved g (⊤ ⊓ T) → Solved g (E := E) T by simp)
    exact ⟨_, fun v => (flat_grade (fun _ => rfl) a v.toOrthogonal
      (v.pull f).toOrthogonal (top_flat _ _ _ v.toOrthogonal) (hR (v.pull f))).1⟩

end

end OAI.NumberTheory.BSD.C10.Actual.Realizer
