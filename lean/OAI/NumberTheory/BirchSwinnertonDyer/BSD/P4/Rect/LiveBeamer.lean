module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headland
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Beamer

/-!
# Reading a live-supported meromorphic system

It suffices to check the `Beamer` axioms on any downward-closed
domain outside of which the step and cell systems vanish. Extend
the meromorphic system by zero temporarily.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Rect
open P3.Stars SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {p : Cfg} {L : Scene → Prop} {X : Raw p C} (x : Valid X) (k : Headland L p.Ok)
variable {M : Subtype L ⥤ IP C}

attribute [local instance_reducible] Pro.const IP.const

structure LiveBeamer (x : Valid X) (k : Headland L p.Ok) (M : Subtype L ⥤ IP C) where
  step (s : p.Plays) : ¬L s.val → ∀ I, IsZero (X.sight.step s I)
  cell (s : p.Plays) : ¬L s.val → ∀ B : Plate, s.val.face = B.face → IsZero (X.sight.cell B)

  see (s : Subtype L) (I : Slab) : M.obj s ⟶ IP.const.obj (X.sight.step (k.incl s) I)
  turn {s t} {I J} (h : Pass s.val t.val I J) :
    see s I ≫ IP.const.map (X.sight.turn h) = M.map (homOfLE h.le) ≫ see t J
  thick {s t : Subtype L} (st : s ≤ t) {A B} (ab : A ≤ B)
      (f : Thick p.height s.val A) (g : Thick p.height t.val B) :
    see s _ ≫ IP.const.map (X.sight.showCell f ≫ X.sight.act ab) =
      M.map (homOfLE st) ≫ see t _ ≫ IP.const.map (X.sight.showCell g)
  sparse (s) {Z} (z : Ind.yoneda.obj Z ⟶ M.obj s) :
    ∃ b, ∀ I, b ≤ I.lo → z ≫ see s I = 0

namespace LiveBeamer


variable [fl : Flooring p]

inductive Certified : {M : Subtype L ⥤ IP C} →
    LiveBeamer x k M → (F : FaceLimit (M ⋙ Pro.const)) → (F.diagram ⟶ x.R) → Prop where
  | mk {N : p.Plays ⥤ IP C} (dry : k.Dry N)
      (b : LiveBeamer x k (k.cut N)) (F : FaceLimit (k.cut N ⋙ Pro.const))
      (n : Beamer x N) (eq : ∀ s I, n.see (k.incl s) I = b.see s I) :
      Certified b F (n.read (Headland.pad (dry.post _) F))


variable {x k} (b : LiveBeamer x k M) (F : FaceLimit (M ⋙ Pro.const))

open Classical in
lemma certified_exists : ∃ r, Certified x k b F r := by
  obtain ⟨N,dry,rfl⟩ := k.exists_cut M
  let n : Beamer x N := {
    see s I := if h : L s then b.see ⟨s,h⟩ I else 0
    turn {s t _ _} h := by
      by_cases ht : L t
      · rw [_root_.dite_eq_left (k.low h.le ht), _root_.dite_eq_left ht]
        exact b.turn (s := ⟨_,k.low h.le ht⟩) (t := ⟨_,ht⟩) h
      · exact (IP.const.map_isZero (b.step t ht _)).eq_of_tgt ..
    thick {s t} st _ _ ab f g := by
      by_cases ht : L t
      · rw [_root_.dite_eq_left (k.low st ht), _root_.dite_eq_left ht]
        exact b.thick (s := ⟨_,k.low st ht⟩) (t := ⟨_,ht⟩) st ab f g
      · exact (IP.const.map_isZero (b.cell t ht _ g.face)).eq_of_tgt ..
    sparse s _ z := by
      by_cases h : L s
      · simpa only [_root_.dite_eq_left h] using b.sparse ⟨_,h⟩ z
      · exact ⟨0,fun _ _ => (IP.const.map_isZero (b.step s h _)).eq_of_tgt ..⟩
  }
  exact ⟨_,.mk dry b F n (fun s _ => _root_.dite_eq_left s.property)⟩

def read : F.diagram ⟶ x.R := (b.certified_exists F).choose
lemma certified : Certified x k b F (b.read F) := (b.certified_exists F).choose_spec


@[instance_reducible] def packet (s : Subtype L) (a) :
    (x.panel (k.incl s)).ip.Packet a (M.obj s) where
  row := fun _ => b.see s _
  narrow := fun _ ij => (b.turn (.self _ ij)).trans
    ((M.map_id s =≫ _).trans (id_comp _))

omit fl in
lemma packet_sparse (s : Subtype L) (a) : (b.packet s a).Sparse := by
  intro _ z
  obtain ⟨c,h⟩ := b.sparse s z
  exact ⟨c,fun _ => h _⟩

def tail (s : Subtype L) (a) : M.obj s ⟶ (x.E (k.incl s)).obj a :=
  (b.packet s a).into (b.packet_sparse s a)

omit fl in
@[reassoc] lemma tail_get (s) {I : Slab} {a} (i : a ≤ I.lo) :
    b.tail s a ≫ (x.E (k.incl s)).get i = b.see s I :=
  (b.packet s a).into_get _ i

@[reassoc] lemma read_probe (i s hs a ha) :
    (b.read F).app i ≫ x.probe (k.incl s) hs a ha =
      F.proj s hs ≫ Pro.const.map (b.tail s a) := by
  have h := b.certified F
  generalize b.read F = r at h ⊢
  cases h with
  | mk d b F n e =>
    have ht : n.tail (k.incl s) a = b.tail s a :=
      (x.E _).ext fun _ => by rw [n.tail_get,tail_get,e]
    rw [n.read_probe, ht, Headland.pad_proj]


@[reassoc] lemma read_cell (i s hs) {A} (f : Thick p.height (k.incl s).val A) (hA) :
    (b.read F).app i ≫ x.RA.app i ≫ x.cell A hA (hs.trans f.face.le) =
      F.proj s hs ≫ Pro.const.map (b.see s _) ≫
        PIP.const.map (X.sight.showCell (s := k.incl s) f) := by
  have h := b.certified F
  generalize b.read F = r at h ⊢
  cases h with
  | mk d b F n e =>
    rw [n.read_cell, ← n.formalSee_show (Headland.pad (d.post _) F) (s := k.incl s) f hs,
      Beamer.formalSee, Headland.pad_proj, e, assoc]


omit fl in
private lemma inside {s : p.Plays} (k : Headland L p.Ok) (h : L s) :
    ∃ a, k.incl a = s := ⟨⟨s,h⟩,rfl⟩

lemma pre_read {N : p.Plays ⥤ IP C}
    (c : Beamer x N) (G : FaceLimit (N ⋙ Pro.const))
    (f : k.cut N ⟶ M)
    (hf : ∀ s I, f.app s ≫ b.see s I = c.see (k.incl s) I)
    (g : G.diagram ⟶ F.diagram)
    (hg : ∀ i s hs, g.app i ≫ F.proj s hs =
      G.proj (k.incl s) hs ≫ Pro.const.map (f.app s)) :
    g ≫ b.read F = c.read G := by
  have h := b.certified F
  generalize b.read F = r at h ⊢
  cases h with
  | mk d b F n e =>
    obtain ⟨t,ht⟩ := Headland.extend d f
    refine NatTrans.ext (funext fun i => c.pre_read G n (Headland.pad (d.post _) F) t ?_ (g.app i) ?_)

    · intro s I
      by_cases hs : L s
      · obtain ⟨a,rfl⟩ := inside k hs
        rw [e,ht,hf]
      · exact (IP.const.map_isZero (b.step s hs I)).eq_of_tgt ..
    · intro s _
      by_cases hs : L s
      · obtain ⟨a,rfl⟩ := inside k hs
        rw [Headland.pad_proj,ht,hg]
      · exact (Pro.const.map_isZero (d s hs)).eq_of_tgt ..


lemma nat_read {Y : Raw p C} {y : Valid Y} {N : Subtype L ⥤ IP C}
    (c : LiveBeamer y k N) (G : FaceLimit (N ⋙ Pro.const))
    (u : X ⟶ Y) (f : M ⟶ N)
    (hf : ∀ s I, b.see s I ≫ IP.const.map (u.app (markStep (k.incl s) I)) = f.app s ≫ c.see s I) :
    b.read F ≫ ((x.hom y u).RMap : x.R ⟶ y.R) =
      F.map G (Functor.whiskerRight f Pro.const) ≫ c.read G := by
  have h := b.certified F
  have h' := c.certified G
  generalize b.read F = r at h ⊢
  generalize c.read G = r' at h' ⊢
  cases h with | mk d b F n e =>
  cases h' with | mk d' c G n' e' =>
  obtain ⟨t,ht⟩ := Headland.extend d' f
  refine NatTrans.ext (funext fun i => n.nat_read (Headland.pad (d.post _) F)
    n' (Headland.pad (d'.post _) G) (x.hom y u) t.app ?_
    ((F.map G (Functor.whiskerRight f Pro.const)).app i) ?_)
  · intro s I
    rw [Valid.hom_hereIP]
    change n.see s I ≫ _ = _
    by_cases hs : L s
    · obtain ⟨a,rfl⟩ := inside k hs
      rw [e,e',ht,hf]
    · exact (IP.const.map_isZero (c.step s hs I)).eq_of_tgt ..

  · intro s _
    by_cases hs : L s
    · obtain ⟨a,rfl⟩ := inside k hs
      rw [Headland.pad_proj, Headland.pad_proj, ht]
      refine ((F.proj _ _ ≫= Tunnel.id_up_ipPIP (f.app a)).trans ?_)
      exact (F.map_app_proj G (Functor.whiskerRight f Pro.const) _ _ _).symm
    · exact (Pro.const.map_isZero (d' s hs)).eq_of_tgt ..

end LiveBeamer
end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
