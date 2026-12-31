module

public import OAI.NumberTheory.Langlands.AG.Higher.Slender
import OAI.NumberTheory.Langlands.AG.Higher.Mandrel.Tilt
import OAI.NumberTheory.Langlands.AG.Higher.Latch

/-!
# Finishing localization

Warp-lifting by subdivision into coherent rooms of guarded singular
simplices satisfying additional admissibility conditions. Impose good
dimension behavior also on the *envelope* (closure on the monomial
parameter space from off the vanishing of all scaling variables in
the sense that each is nonzero). Normalized annihilators guarantee
that it has good absolute bounds in each room, so the extra condition
extends to generic fillings. Together with guarding this ensures
snugness, so relative cycles can be lifted as desired.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space


open _root_.Topology simplex Run Mandrel
open scoped RatTopology
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]
variable {t : ℕ} {F : Set (Chord (Fin (t+1)))} {X : Space k} [Good X]
    (b : Band F) {i : ℤ} {s : Set (pad X (t+1)).BasePts}

namespace Storm

open Langlands

/-- Good part of the hull and its closure. -/
def good (s : Set (pad X (t+1)).BasePts) :=
  {a ∈ hull b s | matchAt a.2 ∧ a.2 ∉ Bad k b}

def envelope (s : Set (pad X (t+1)).BasePts) :=
  closure (good b s)

section Eye
variable (e : Eye X)
abbrev Vars (e : Eye X) (t : ℕ) := e.ι ⊕ Fin (t+1)
def pre : Vars e t → (pad e.Y (t+1) ⟶ axis k) :=
  Sum.elim (fun j => prod.fst ≫ e.f j) (fun j => prod.snd ≫ simplex.coord j)
def notes : Vars e t → (Ray (Fin (t+1)) →+ ℕ) := Sum.elim (fun _ => 0) note

def after : Vars e t → (e.Y ×ₛ Mandrel k b ⟶ axis k) :=
  Sum.elim (fun j => prod.fst ≫ e.f j) (fun j => prod.snd ≫ v ≫ plane.eval j)

structure Sheet (i : ℤ) (s : Set (pad X (t+1)).BasePts) where
  music : Score k (Fin (t+1)) (Vars e t) (i+t)
  notes : music.v = notes e
  rest : ∀ a ∈ (along e.j _).app ⁻¹' s, music.Rest (fun j => (pre e j).app a)

lemma sheet (cs : IsConstructible s) (h : Weft i s) : Nonempty (Sheet e i s) := by
  have hz : Thin ((along e.j _).app ⁻¹' s) (i+t) := by
    rw [Thin, ← wt_inj (along e.j _) (c_pre _ cs) (e.on _).injective.injOn]
    exact (h.thin.mono (by omega)).sub (Set.image_preimage_subset ..)
  obtain ⟨m,v,r⟩ := Score.compose (hz.scribes (pre e)) (notes e)
  exact ⟨⟨m,v,r⟩⟩

variable {e}
abbrev touch (e : Eye X) (Z : Space k) := prod.map e.j (𝟙 Z)

section
omit [Biv (Space k)] [Orientation k] [Desk k] [Good X]
set_option backward.isDefEq.respectTransparency.types false in
lemma tune (r : Sheet e i s) (u : e.Y.BasePts) (p : (Mandrel k b).BasePts) (hp : matchAt p) :
    (fun j => Mul.mul (α:=k) ((after b e j).app (u,p)) (glaze (R:=k) b (y.app p) (r.music.v j))) =
    (fun j => ((pre e j).app (u,x.app p) : k)) := by
  rw [r.notes]
  funext j
  cases j with
  | inl j => change _ * glaze (R:=k) b _ (0 : _ →+ ℕ) = _; simp [glaze]; rfl
  | inr j => exact hp j

lemma read_good (r : Sheet e i s) :
    (touch e _).app ⁻¹' good b s ⊆
      {a | r.music.Reads b (y.app a.2) (fun j => (after b e j).app a)} := by
  rintro ⟨u,p⟩ ⟨hx,hp,n⟩
  exact Set.mem_ofPred.mpr (r.music.reads b (y:=y.app p) (fun j w => n ⟨j,w⟩)
    ((congrArg r.music.Rest (tune b r u p hp)).mpr (r.rest (u,x.app p) hx)))

end

omit [Good X] in
lemma read_envelope (r : Sheet e i s) :
    (touch e _).app ⁻¹' envelope b s ⊆
      {a | r.music.Reads b (y.app a.2) (fun j => (after b e j).app a)} :=
  (e.on _).isOpenMap.preimage_closure_subset_closure_preimage.trans
    (closure_minimal (read_good b r) (r.music.closed b (after b e) (prod.snd ≫ y)))

lemma local_jigs (r : Sheet e i s) (h : r.music.forms ⊆ F) (c : Lens b) :
    c.Jigs ((touch e _).app ⁻¹' envelope b s) i := by
  intro a
  let g := post e.Y c.seatMap
  apply Scribes.thin (f:=fun j => g ≫ after b e j)
  · refine r.music.heard b (y:=c.scale.app a) h c.tone
      (fun j w => by rw [Lens.scale_idle _ _ w]; exact one_ne_zero) ?_
    rintro ⟨z,p⟩ ⟨h',hp⟩
    rw [← show c.freeMap.app p = a from hp]
    exact read_envelope b r (a:=g.app (z,p)) h'
  · exact (c_pre _ (c_pre _ isClosed_closure.cstr)).inter (c_pre _ isClosed_singleton.cstr)
  · rintro ⟨z,p⟩ ⟨-,hp⟩ ⟨z',q⟩ ⟨-,hq⟩ t
    refine Prod.ext (e.sep (funext fun j => congrFun t (.inl j)))
      (c.seat_ext ((show c.freeMap.app p = a from hp).trans
        (show c.freeMap.app q = a from hq).symm) (fun j => ?_))
    exact (c.raw_out p j).symm.trans ((congrFun t (.inr (c.i.succAbove j))).trans (c.raw_out q j))

end Eye

lemma jigging {J : Type} [Finite J] (e : J → Eye X)
    (cover : ∀ x : X.BasePts, ∃ j, x ∈ Set.range (e j).j.app)
    (r : ∀ j, Sheet (e j) i s) (h : ∀ j, (r j).music.forms ⊆ F)
    (c : Lens b) :
    c.Jigs (envelope b s) i := by
  intro a
  refine (thin_union (fun j => (local_jigs b (r j) (h j) c a).image (touch (e j) _))).sub ?_
  rintro ⟨x,p⟩ hx
  obtain ⟨j,z,rfl⟩ := cover x
  exact Set.mem_iUnion.mpr ⟨j,(z,p),hx,rfl⟩

def tape (i) (s : Set (pad X (t+1)).BasePts) :=
  guarded (hull b s) i ⊓ warp i (envelope b s)

def loom (i : ℤ) (s : Set (pad X (t+1)).BasePts) : b.Colors (Mandrel k b) where
  pool n := {q | q ∈ tape b i s n ∧ Compatible q}
  act := active
  mute := muted
  pair := mute_pair

lemma royal (cs : IsConstructible s) (h : Weft i s)
    (jig : ∀ c : Lens b, c.Jigs (envelope b s) i) :
    Royal (loom b i s).hall := by
  apply Band.Colors.royal
  rintro S Z ⟨t,j,a⟩ sub
  let c : Lens b := ⟨S,Z,sub,t,j,a⟩
  have l : Light (tape b i s) c.seatMap c.index :=
    (guarded_light (c_pre _ cs) (c.hull_jigs cs h)).inf
      (warp_light _ _ (c_pre _ isClosed_closure.cstr) ((jig c).total isClosed_closure.cstr))
  rw [show (loom b i s).room S Z =
      (fun n => {q | q ∈ tape b i s n ∧ Tuned q S Z}) by
    ext n q
    exact ⟨fun w => ⟨w.1.1,w.1.2,w.2.1,w.2.2⟩,
      fun w => ⟨⟨w.1,w.2.compat⟩,w.2.active,w.2.muted⟩⟩]
  exact (l.adjust (Q:=fun n => {q | q ∈ tape b i s n ∧ Tuned q S Z}) (fun _ _ w a => ⟨l.stable w.1 a,w.2.pre _⟩)
    (fun _ _ => ⟨fun w => ⟨w,c.tuned.pre _⟩,And.left⟩)).solid
    (.refl _) _ (fun _ _ w => c.lift w.2)

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] in
lemma fits {a m} {q} (w : q ∈ (loom b i s).hall a m) :
    (q ≫ x) ∈ roof (warp i s) (𝟙 _) a m := by
  refine ⟨w.1.1.1.1,fun _ z j hj => ?_⟩
  obtain ⟨r,p,g⟩ := w.2.2 ⟨j,hj⟩
  exact w.1.2.zero p (g hj) z

lemma snug_or {q : Sig (Mandrel k b) (t+1)}
    (w : q ∈ (loom b i s).hall Set.univ (t+1)) :
    (∃ a j, j ∉ a ∧ Inside a (q ≫ x)) ∨
    Snug i ((post X (q ≫ x)).app ⁻¹' s) := by
  rcases ((guard_succ ..).mp w.1.1.1.2).1 with ⟨j,hj⟩ | h
  · obtain ⟨k,hk⟩ := b.ne j
    exact .inl ⟨(b.charge j)ᶜ,k,fun a => a hk,fun _ z i hi =>
      w.1.2.zero hj (not_not.mp hi) z⟩
  · refine .inr ⟨(post X q).app ⁻¹' envelope b s,
      isClosed_closure.preimage (rat_app _), w.1.1.2,
      (h.mono (by omega)).sub (fun z u => ⟨u.1,?_⟩)⟩
    by_contra e
    exact u.2 (subset_closure (show (post X q).app z ∈ good b s from
      ⟨u.1,w.1.2 z.2,e⟩))

lemma weft0 (s : Set (pad X 0).BasePts) : Weft i s :=
  fun m a _ => (Thin.empty _).sub (fun z _ => by
    cases m
    · exact isEmptyElim z.2
    · exact Fin.elim0 (a 0))

lemma anchor : ((loom b i s).hall ∅ 0).Nonempty := by
  let q : Sig (Mandrel k b) 0 :=
    prod.lift (baseConst _ (show (plane k b.J ×ₛ plane k (Fin (t+1))).BasePts from
      (fun _ => 0, fun _ => 0))) (arrow Fin.elim0)
  obtain ⟨u,m,a⟩ := quiet q
  refine ⟨q,(loom b i s).bare ⟨⟨⟨weft0 _,?_⟩,weft0 _⟩,u⟩ a m _⟩
  rw [Mandrel.guard]; trivial

end Storm

open Storm

public theorem Lock.proved (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] :
    Lock k := by
  refine lock_of ?_
  intro X _ i t s _ cs h
  obtain ⟨J,_,e,cover⟩ := eyes (X:=X) p
  let r (j : J) := (sheet (e j) cs h).some
  obtain ⟨b⟩ := band_exists (Set.finite_iUnion (fun j => (r j).music.finite))
  exact ⟨Mandrel k b,(loom b i s).hall,x,
    royal b cs h (jigging b e cover r (fun j => Set.subset_iUnion (fun j => (r j).music.forms) j)),
    anchor b,fun _ _ _ => fits b,fun _ => snug_or b⟩
