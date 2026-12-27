module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Narrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Stations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Recipe

/-!
Reading Spell recipes via stations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact


open Raw BSDSpec Formal
open SharedCat hiding Faces

variable {C : P4.Context} {I J : Finset ℝ} {S : Finset Nat.Primes}
    (D : Sheet C) (live : ↑I ⊆ C.model.axes)
    {m n : Mode (world S)}

abbrev here (a : Star (world S) I) : Wheel C (node m) :=
  wheel C live (atMode m a)

abbrev finiteObj (M : FAb) : FiniteAb := ⟨M.obj, inferInstance⟩

/-- Translate a raw label action to the Spell for this mode. -/
theorem act {a : Star (world S) I} {M N : FAb} {f : Raw.Paint → (M ⟶ N)}
    (hf : (node m).Label a.val.face f) :
    (spell S D live).act m (atMode m a) (finiteObj M) (finiteObj N)
      (fun x => (f x).hom) =
        (D.venueC .f (node m)).act (here live a) f := by
  refine (spell_act live D _ (label_iff.mpr (hf.map (fun u => u.hom)))).trans ?_
  exact ((D.venueTag _).act_relates (here live a) hf).child .f


theorem drift {a b : Windmill m I} (h : a.val ≤ b.val) (M : FAb) :
    (spell S D live).move (a := a) (b := b) le_rfl h (finiteObj M) =
      (D.venueC .f (node m)).res (a := wheel C live a) (b := wheel C live b)
        (wheel_le live h) M :=
  FTag.Maps.child_congr (move_maps (le_refl D) le_rfl (wheel_le live h) M)
    (D.res_maps (homOfLE (show wheel C live a ≤ wheel C live b from wheel_le live h)) M)
    (congrArg _ (Sheet.systemV_map ..).symm) .f

private theorem draw {A : Type 1} [LargeCategory A] [Abelian A]
    {X Y : A} {t : FTag X} {u : FTag Y} {f : X ⟶ Y} (mf : t.Maps u f)
    (h : Feeds u.ba f) [IsIso t.ba]
    (v : t.f ⟶ t.b) (e : v ≫ t.bf = 𝟙 _) :
    (v ≫ t.ba) ≫ u.cert h = mf.f := by
  rw [← mf.total_cert, t.total_eq, Category.assoc, Category.assoc,
    IsIso.hom_inv_id_assoc, ← Category.assoc, e, Category.id_comp]

theorem drawTap (a : Windmill m I) (T : FiniteAb) :
    (warp D).turn.app T.obj ≫ (spell S D live).tap m a T =
      (D.tap_maps (wheel C live a) (ab T)).child .f := by
  have : Finite T.obj := T.prop
  have : Module.Finite ℤ T.obj := .of_finite
  have : IsIso (D.wTagObj (ab T).obj).ba := D.wTag_ba T.obj
  exact draw (D.tap_maps (wheel C live a) (ab T)) _
    ((inv D.wTag.bf).app T.obj)
    (NatTrans.congr_app (IsIso.inv_hom_id D.wTag.bf) T.obj)

theorem say {X : Station (node m)} {Y : Station (node n)}
    (r : Route X Y) (a : Star (world S) I) {k} (hk : k ∈ a.val.face)
    {tags : Finset ℝ → Laurent.Paint → (ℝ → Y.Q) → Prop}
    (ht : ∀ f x g, tags f x g ↔ Y.seat.Tags f x g) :
    Says n tags a (fun x => (r.turn a.val.face k a.val.root x).hom) where
  label := label_iff.mpr ((r.label_turn hk a.val.root_mem).map (fun f => f.hom))
  off x h := by
    have t : ¬ Y.seat.Hit a.val.face x :=
      fun ⟨g,hg⟩ => h ⟨g,(ht _ _ _).mpr hg⟩
    rw [r.turn_miss _ _ t]; rfl

theorem along {X : Station (node m)} {Y : Station (node n)}
    (r : Route X Y) (e : m ≤ n)
    (a : Star (world S) I) (k) (s : Faces J) (ha) :
    (r.complexMapC .f D J).f k ≫ peek D Y k s (here live a) ha =
      peek D X k s (here live a) ha ≫
        hop (spell S D live) e (le_refl a) (finiteObj X.A) (finiteObj Y.A)
          (fun x => (r.turn a.val.face a.val.root a.val.root x).hom) := by
  refine (route_peek D r k s (here live a) ha).trans ?_
  erw [hop, act D live (r.label_turn a.val.root_mem a.val.root_mem)]
  rfl

theorem alongRes (X : Station (node m)) (a b : Star (world S) I) (h : a ≤ b) :
    Pro.const.map (X.transport.arrow (D.venueC .f _)
      (show here live a ≤ here live b from spokes_le.mpr h)) =
    hop (spell S D live) (le_refl m) h (finiteObj X.A) (finiteObj X.A)
      (fun x => ((Route.refl X).turn b.val.face a.val.root b.val.root x).hom) := by
  erw [hop, act D live ((Route.refl X).label_turn (h.1 a.val.root_mem) b.val.root_mem),
    drift]
  rfl

theorem receive (X : Station (node m))
    {tags : Finset ℝ → Laurent.Paint → (ℝ → X.Q) → Prop}
    (ht : ∀ f x g, tags f x g ↔ X.seat.Tags f x g)
    {j : ℕ} (s : Faces J) (h : s.val.card = j+1)
    (a : Star (world S) I) (ha : s.val ⊆ a.val.face)
    (E : FiniteAb) (f : E.obj ⟶ X.ambient.X j) :
    ∃ l, Says m tags a l ∧
      (∀ x g, tags a.val.face x g →
        l x = (f ≫ X.sample (g ∘ vertex s h)) ≫ (X.tick (g a.val.root)).hom) ∧
      (D.PWC .f).map f ≫ (X.evalC .f D J).f j ≫ peek D X j s (here live a) ha =
        Pro.const.map ((warp D).turn.app E.obj ≫
          (spell S D live).tap m (atMode m a) E ≫
          (spell S D live).act m (atMode m a) E (finiteObj X.A) l) := by
  let t := here (m := m) live a
  have ht' := ear_label X s h t (T := ab E) f ha
  refine ⟨fun x => (ear X s h t (T := ab E) f x).hom,
    ⟨label_iff.mpr (ht'.map (fun u => u.hom)), ?_⟩, ?_, ?_⟩
  · intro x hx
    have miss : ¬ X.seat.Hit a.val.face x :=
      fun ⟨g,hg⟩ => hx ⟨g,(ht _ _ _).mpr hg⟩
    change f ≫ X.listen _ _ _ x = 0
    rw [X.listen_miss _ _ miss, comp_zero]
  · intro x g hg
    change f ≫ X.listen _ _ _ x = _
    rw [X.listen_tags a.val.root_mem (fun i => ha (FaceRead.mem _ _ i))
      ((ht _ _ _).mp hg), Category.assoc]
    rfl
  · refine (hear D X s h t (T := ab E) f ha).trans ?_
    erw [act D live ht', ← Category.assoc, drawTap]


variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [CompactSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H] [SecondCountableTopology H]

structure Pointer (i : G →ₜ* H) where
  ptr : C(H,G)
  one : ptr 1 = 1
  mul (g d) : ptr (g * i d) = ptr g * d

variable {i : G →ₜ* H} (hi : Function.Injective i)
    (s : Seat (node m) i) (p : Pointer i)

abbrev Pointer.dial (p : Pointer i) : Dial i G := ⟨ContinuousMonoidHom.id _, p.ptr, p.one, p.mul⟩

abbrev pst (M : Coeff G) := s.station p.dial (rep M)

abbrev target (s : Seat (node m) i) (p : Pointer i) (J : Finset ℝ) : Target (wire D) (cochains i hi) where
  obj M := (pst s p M).complexC .f D J
  map a := (s.coeff p.dial (arrow a)).complexMapC .f D J
  eval M := (pst s p M).evalC .f D J
  natural a := (s.coeff p.dial (arrow a)).eval_naturalC .f D J
  ident M := (s.complexC .f D p.dial J).map_id (rep M)
  comp a b := (s.complexC .f D p.dial J).map_comp (arrow a) (arrow b)
  ses _ _ h := ses_iff.mpr (s.complex_isSESC .f D p.dial J (ses_arrow h))

abbrev read (hj : J ⊆ I)
    {tags : Finset ℝ → Laurent.Paint → (ℝ → H) → Prop}
    (ht : ∀ f x g, tags f x g ↔ s.Tags f x g) :
    Reading (spell S D live) (warp D) J m tags p.ptr (target D hi s p J) where
  rows M := rows D live (node_le (Or.inl rfl)) (pst s p M) hj
  narrow M := rows_narrow D live (node_le (Or.inl rfl)) (pst s p M) hj
  restrict M a b h := by
    let r := Route.refl (pst s p M)
    refine ⟨_, say r b (h.1 a.val.root_mem) ht, ?_, alongRes D live (pst s p M) a b h⟩
    intro x g hg
    have t := r.turn_tags (h.1 a.val.root_mem) b.val.root_mem ((ht _ _ _).mp hg)
    dsimp only [r] at t
    rw [Route.refl_ab, Category.id_comp] at t
    exact congrArg (fun u => u.hom) t
  coeff f a := by
    let r := s.coeff p.dial (arrow f)
    refine ⟨_, say r a a.val.root_mem ht, ?_, along D live r le_rfl a⟩
    intro x g hg
    have hm : r.Matched := s.matched_coeff p.dial (arrow f)
    exact congrArg (fun u => u.hom) (hm.turn_hit a.val.root_mem ⟨g,(ht _ _ _).mp hg⟩)
  eval M k t hs a ha E f := by
    obtain ⟨l,hl,on,h⟩ := receive D live (pst s p M) ht t hs a ha E f
    refine ⟨l,hl,?_,h⟩
    intro x g hg y
    rw [on _ _ hg]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
