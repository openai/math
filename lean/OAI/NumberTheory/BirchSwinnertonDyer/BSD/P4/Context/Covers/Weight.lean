module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Scope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd

/-!
# Load comparisons for a single placement

`load_square` controls a rank gap for changes of cutoff and/or
twist, via another two such gaps after a contact pair of increases.
Unlike in a null-twist calculation one does not directly appeal
to a rank formula. The frame supplies a **pullback**, and injectivity
of the comparison maps suffices to obtain the desired inequality;
we need no pushout.

`Plank` is a trick to avoid going to a particular length realization:
if a rank gap is detected on two sides (i.e. in the Obj category
any arrow into the larger object, projecting into old objects
on both sides, already lands in the old one), then both side-gap
projectors together with a retraction to the old object give an
injection; representability throughout makes it split, so we get
a rank bound by subadditivity.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

section
variable (R : Realization) {X Y : Raw R.A}

lemma weight_gap (a : X ⟶ Y) (r : Y ⟶ X) (e : a ≫ r = 𝟙 _) :
    R.rankA.raw (𝟙 Y - r ≫ a) = R.rankA.raw (𝟙 Y) - R.rankA.raw (𝟙 X) := by
  have i : (r ≫ a) ≫ r ≫ a = r ≫ a := by rw [Category.assoc, ← Category.assoc a, e, Category.id_comp]
  have w : R.rankA.raw (r ≫ a) = R.rankA.raw (𝟙 X) := R.rankA_retract _ _ e
  rw [eq_sub_iff_add_eq,← w, ← R.rankA_add_orthogonal,sub_add_cancel]
  · rw [Preadditive.sub_comp,Category.id_comp,Preadditive.comp_sub,Category.comp_id,i,sub_self,sub_zero]
  · exact i
  · rw [Preadditive.comp_sub,Category.comp_id,i,sub_self]

end

section
open Limits
variable {P : Type*} [Category.{0} P] [Preadditive P] {R : Realization}

structure Plank (P : Type*) [Category.{0} P] [Preadditive P] where
  X : Obj P
  Y : Obj P
  x : P
  y : P
  src : RepBy X x
  tgt : RepBy Y y
  up : X ⟶ Y
  [mono : Mono up]

attribute [instance] Plank.mono
namespace Plank

variable (F : P ⥤ Raw R.A) [F.Additive] (p : Plank P)

abbrev cost :=
  R.rankA.raw (𝟙 (F.obj p.y)) - R.rankA.raw (𝟙 (F.obj p.x))

lemma repX : (reps P).essImage p.X := ⟨_,⟨p.src.iso.symm⟩⟩
lemma repY : (reps P).essImage p.Y := ⟨_,⟨p.tgt.iso.symm⟩⟩

instance : IsSplitMono p.up := Obj.splitMono p.repX p.repY _

abbrev r := retraction p.up

abbrev gap := 𝟙 _ - p.r ≫ p.up

lemma gap_cost :
    R.rankA.raw (F.map (p.tgt.send p.tgt p.gap)) = cost F p := by
  rw [gap,RepBy.send_sub,RepBy.send_id,RepBy.send_comp _ p.src,Functor.map_sub,F.map_id,
    F.map_comp]
  apply weight_gap
  rw [← F.map_comp,← RepBy.send_comp,IsSplitMono.id,RepBy.send_id,F.map_id]

lemma test {T} (i : T ⟶ p.Y) :
    i ≫ p.gap = 0 ↔ ∃ j, j ≫ p.up = i := by
  rw [gap, Preadditive.comp_sub,Category.comp_id,sub_eq_zero]
  constructor
  · exact fun h => ⟨i ≫ p.r,by rw [Category.assoc,← h]⟩
  · rintro ⟨_,rfl⟩
    rw [Category.assoc, ← Category.assoc p.up, IsSplitMono.id,Category.id_comp]

variable [HasFiniteBiproducts P]
attribute [local instance] Abelian.hasFiniteBiproducts

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts in
private lemma both {X Y} (x : (reps P).essImage X) (y : (reps P).essImage Y) :
    (reps P).essImage (X ⊞ Y) := by
  let := hasBinaryBiproducts_of_finite_biproducts P
  obtain ⟨i,⟨a⟩⟩ := x
  obtain ⟨j,⟨b⟩⟩ := y
  exact ⟨_,⟨(reps P).mapBiprod i j ≪≫ biprod.mapIso a b⟩⟩

variable (b c : Plank P)

private lemma joint (f : p.Y ⟶ b.Y) (g : p.Y ⟶ c.Y)
    (e : ∀ {T} (i : T ⟶ p.Y), i ≫ f = 0 → i ≫ g = 0 → i ≫ p.r = 0 → i = 0) :
    ∃ (u : p.X ⟶ p.Y) (v : b.Y ⟶ p.Y) (w : c.Y ⟶ p.Y), p.r ≫ u + (f ≫ v + g ≫ w) = 𝟙 _ := by
  let k := biprod.lift p.r (biprod.lift f g)
  have : Mono k := Preadditive.mono_of_cancel_zero _ (fun i h => e i
    (by simpa [k] using h =≫ biprod.snd ≫ biprod.fst)
    (by simpa [k] using h =≫ biprod.snd ≫ biprod.snd)
    (by simpa [k] using h =≫ biprod.fst))
  have := Obj.splitMono p.repY (both p.repX (both b.repY c.repY)) k
  let m := retraction k
  let n := biprod.inr ≫ m
  refine ⟨biprod.inl ≫ m,biprod.inl ≫ n,biprod.inr ≫ n,?_⟩
  rw [← Category.assoc f,← Category.assoc g,← Preadditive.add_comp,← biprod.lift_eq]
  unfold n
  rw [← Category.assoc,← Category.assoc,← Preadditive.add_comp,← biprod.lift_eq]
  exact IsSplitMono.id k

omit [HasFiniteBiproducts P] in
private lemma gap_bound (f : p.Y ⟶ b.Y) (u : b.Y ⟶ p.Y) :
    R.rankA.raw (F.map (p.tgt.send p.tgt ((f ≫ b.gap) ≫ u))) ≤ cost F b := by
  rw [RepBy.send_comp _ b.tgt,RepBy.send_comp _ b.tgt,F.map_comp,F.map_comp,← gap_cost]
  exact (Rank.raw_comp_le_left ..).trans (Rank.raw_comp_le_right ..)

private lemma detect (f : p.Y ⟶ b.Y) (g : p.Y ⟶ c.Y)
    (e : ∀ {T} (i : T ⟶ p.Y), (∃ j, j ≫ b.up = i ≫ f) → (∃ j, j ≫ c.up = i ≫ g) →
      (∃ j, j ≫ p.up = i)) :
    cost F p ≤ cost F b + cost F c := by
  obtain ⟨u,v,w,t⟩ := p.joint b c (f ≫ b.gap) (g ≫ c.gap) (by
    intro T i l r s
    obtain ⟨j,rfl⟩ := e i ((b.test _).mp (by rw [Category.assoc,l]))
      ((c.test _).mp (by rw [Category.assoc,r]))
    rw [Category.assoc,IsSplitMono.id,Category.comp_id] at s
    rw [s,zero_comp])
  rw [cost,sub_le_iff_le_add',← F.map_id p.y,← p.tgt.send_id,← t,
    RepBy.send_add,RepBy.send_add,F.map_add,F.map_add]
  refine (Rank.raw_add_le ..).trans (add_le_add ?_ ((Rank.raw_add_le ..).trans
    (add_le_add (p.gap_bound ..) (p.gap_bound ..))))
  rw [RepBy.send_comp _ p.src,F.map_comp]
  exact (Rank.raw_comp_le_left ..).trans (R.rankA_le_target _)

/-- A pullback bounds the increase of rank by the sum of the increases
on the two sides. All comparison arrows into the upper corner are read
inside the new target of that corner (which need not have a representation). -/
lemma square {L M : Obj P} (j : L ⟶ M) (mj : Mono j)
    {x : p.X ⟶ b.X} {y : p.X ⟶ c.X} {l : b.X ⟶ L} {m : c.X ⟶ L}
    (pull : IsPullback x y l m)
    (f : p.Y ⟶ b.Y) (g : p.Y ⟶ c.Y) (t : p.Y ⟶ M) (mt : Mono t)
    (u : b.Y ⟶ M) (v : c.Y ⟶ M)
    (f1 : f ≫ u = t) (g1 : g ≫ v = t)
    (p1 : p.up ≫ t = x ≫ l ≫ j)
    (b1 : b.up ≫ u = l ≫ j)
    (c1 : c.up ≫ v = m ≫ j) :
    cost F p ≤ cost F b + cost F c := by
  refine p.detect F b c f g ?_
  rintro T i ⟨r,hr⟩ ⟨s,hs⟩
  have hl : r ≫ l ≫ j = i ≫ t := by rw [← b1,← Category.assoc,hr,Category.assoc,f1]
  have hm : s ≫ m ≫ j = i ≫ t := by rw [← c1,← Category.assoc,hs,Category.assoc,g1]
  exact ⟨pull.lift r s (by rw [← cancel_mono j,Category.assoc,Category.assoc,hl,hm]),
    by rw [← cancel_mono t,Category.assoc,p1,pull.lift_fst_assoc,hl]⟩

end Plank
end

variable {x y z' : Wrd ↥s} {D E F : ScaleD s}

abbrev space (h : C.Covers G s) (x : Wrd ↥s) :=
  h.seat.monotone'.functor ⋙ h.openLock.book x

abbrev rent (_h : C.Covers G s) (x : Wrd ↥s) := x.margin C.model.cost

lemma frameSeat :
    IsFrame (h.rent x) (h.rent x) FrameRule (RΓ (h.space x)) := by
  let g := GeoMap.const Pole Seam h.solo.b.u
  have e : g.scale ∘ h.rent x = h.solo.margins (h.validSolo x) 0 := by
    ext a i
    simp [WX.margins]
    rfl
  exact (h.solo.frameG (.clear _) (h.validSolo x) 0).precomp g (fun _ _ h _ => h)
    (g.preservesFrameRule (.const ..)) e e

abbrev Well (h : C.Covers G s) (x : Wrd ↥s) (D : ScaleD s) :=
  D.WideWith (h.rent x)

lemma Well.conc (w : h.Well x D) :
    Concentrated (h.openLock.book x) (h.seat D) :=
  frameSeat.toInertia.concentrated w

lemma Well.read (w : h.Well x D) : Nonempty (Read h.openLock x D) :=
  Read.exists_read w.conc

namespace Above

abbrev rise (a : h.Above x D y E) :
    h.openLock.sec x D ⟶ h.openLock.sec y E :=
  (a.op _).eval

instance (a : h.Above x D y E) : Mono a.rise :=
  (Climb.op a.climb a.le).choose_spec.2

lemma rise_trans (a : h.Above x D y E) (b : h.Above y E z' F) :
    a.rise ≫ b.rise = (a.trans b).rise := by
  unfold rise
  rw [← Licence.eval_comp]
  exact Licence.eq _ _ (Licence.eq_clear _ _
    (Licence.clear_comp _ _ (a.clear _) (b.clear _)) ((a.trans b).clear _))

lemma rise_up (l : D ≤ E) :
    (up l).rise = (Γ (h.space x)).map (homOfLE l) :=
  (Licence.eq _ _ (Licence.eq_clear _ _ ((up l).clear _) (Licence.clear_up l))).trans (Licence.eval_up l)

lemma pull {U} {a b} (ct : Contact a b)
    (ab : D + a.val = E) (ac : D + b.val = F) (bd : E + b.val = U)
    (p : D ≤ E) (q : D ≤ F) (r : E ≤ U) (l : F ≤ U) :
    IsPullback ((up p).rise (h := h) (x := x)) (up q).rise (up r).rise (up l).rise := by
  rw [rise_up p,rise_up q,rise_up r,rise_up l]
  exact ((frameSeat.cartSq_H0 ct).of_iso (ΓzeroIso _)).at' ab ac bd _ _ _ _

abbrev plank (a : h.Above x D y E) (s : Read h.openLock x D) (t : Read h.openLock y E) :
    Plank h.solo.vp :=
  { X := _, Y := _, x := _, y := _
    src := s.rep, tgt := t.rep, up := a.rise }

end Above

open scoped Classical in
def load (h : C.Covers G s) (x : Wrd ↥s) (D : ScaleD s) :=
  if w : Nonempty (Read h.openLock x D) then C.R.rankA.raw (𝟙 w.some.out) else 0

lemma Read.load_eq (s : Read h.openLock x D) :
    h.load x D = C.R.rankA.raw (𝟙 s.out) := by
  have w := Nonempty.intro s
  rw [load,dite_eq_left w]
  exact C.R.rankA_eq_of_iso ((VP.eval ()).mapIso (w.some.rep.cmp s.rep))

lemma load_null (w : h.Well x D) (u : D.Null) (p : Nat.Primes) :
    h.load x D = Fintype.card x.ι * (∏ i : ↥s, (D.width i + x.margin (Letter.mean p) i)) /
      C.R.b ^ Fintype.card ↥s := by
  obtain ⟨S⟩ := w.read
  erw [S.load_eq,WX.rank_formula (h.validSolo x) w.conc () _ (S.rep.change (VP.eval ())) p,
    seat_eval, GM.val_null]
  · simp
  · exact u
  · rw [seat_eval]
    change D.graph.IsAcyclic
    have e : D.graph = ⊥ := by ext i j; simp [u i j]
    rw [e]
    exact SimpleGraph.isAcyclic_bot

abbrev LoadGap (h : C.Covers G s) (x y : Wrd ↥s) (Q : ScaleD s) (D : ScaleD s) :=
  h.load y (D+Q) - h.load x D

open Above

lemma load_square {Q} (c : h.Climb x y) (l : 0 ≤ Q)
    {a b} (ct : Contact a b)
    (ab : D + a.val = E) (ac : D + b.val = F)
    (w : h.Well x D ∧ h.Well y (D+Q))
    (m : h.Well x E ∧ h.Well y (E+Q))
    (n : h.Well x F ∧ h.Well y (F+Q)) :
    h.LoadGap x y Q D ≤ h.LoadGap x y Q E + h.LoadGap x y Q F := by
  obtain ⟨A⟩ := w.1.read; obtain ⟨A'⟩ := w.2.read
  obtain ⟨B⟩ := m.1.read; obtain ⟨B'⟩ := m.2.read
  obtain ⟨C⟩ := n.1.read; obtain ⟨C'⟩ := n.2.read
  let U := E + b.val
  have p : D ≤ E := ab ▸ le_add_of_nonneg_right a.2
  have q : D ≤ F := ac ▸ le_add_of_nonneg_right b.2
  have r : E ≤ U := le_add_of_nonneg_right b.2
  have s : F ≤ U := by rw [← ac]; exact add_le_add p le_rfl
  have climb T : h.Above x T y (T+Q) := ⟨c,le_add_of_nonneg_right l⟩
  have go {V W} (t : V ≤ W) : h.Above y (V+Q) y (W+Q) := up (add_le_add t le_rfl)
  unfold LoadGap
  rw [A.load_eq,A'.load_eq,B.load_eq,B'.load_eq,C.load_eq,C'.load_eq]

  refine Plank.square (VP.eval ()) ((climb _).plank A A') ((climb _).plank B B')
    ((climb _).plank C C') (climb U).rise inferInstance
    (pull ct ab ac rfl p q r s)
    (go p).rise (go q).rise (go (p.trans r)).rise inferInstance (go r).rise (go s).rise
    (rise_trans ..) (rise_trans ..) ?_ ?_ ?_
  all_goals unfold plank; dsimp only; rw [rise_trans,rise_trans]
  rw [rise_trans]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
