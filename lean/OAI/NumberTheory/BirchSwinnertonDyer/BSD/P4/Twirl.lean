module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula

/-!
# Comparing branch removal on bands

Commute through the zigzags on marks of a common length,
tolerating payment of a further fee **after** the square.
This suffices for equality of band morphisms, by testing on
intervals at this extra offset.

Applies in particular to unary pin operations, here Betti.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.BranchPose

open P2 SharedCat _root_.CategoryTheory CategoryTheory Pose.Lays

attribute [local irreducible] Γ Γmap
attribute [local instance_reducible] QSlot

variable {C : Context} {W : WX C} [Nonempty W.α]

section

variable {p q r s : W.Pose}
variable {X Y Z S : W.α → Ribbon} {b : W.α → Branch}
variable {x : p.Lays X} {y : q.Lays Y} {z : r.Lays Z} {u : s.Lays S}
variable (l : W.BranchPose x y b) (m : W.BranchPose z u b)
variable (v : W.Plc)

private lemma further {a c} (pay : a + m.cost ≤ c)
    {t d d'} (len : t = d) (len' : d = d')
    (h : (u.wireBox.boxR v c d).Refines (u.wireBox.boxR v (c+m.cost) d')) :
    ∃ g, (m.passR v pay len).zig.check ≫ g = h.hom := by
  subst d'
  exact m.moreR v pay len

lemma twirl {F : LocalMoves X Z v} {G : LocalMoves Y S v}
    (lift : ∀ {a c} (pl : a + l.cost ≤ c) (pm : a + m.cost ≤ c)
      {i j i' j'} (ha : v.get a = -i) (hc : v.get c = -i')
      (len : j-i = j'-i'),
      ∃ f g,
        (l.passR v pl len).zig.Sq (m.passR v pm len).zig f g ∧
        x.records.OnR z.records v j j ha ha F f ∧
        y.records.OnR u.records v j' j' hc hc G g)
    (k) :
    (Ribbon.remove C (X k) (Y k) (b k)).localMap (v k) ≫ G k =
      F k ≫ (Ribbon.remove C (Z k) (S k) (b k)).localMap (v k) := by
  apply Wide.Band.Hom.ext
  intro start stop
  let i : W.Depth := Ctrl.const _ start
  let a := v.single (-i)
  let c := (a + l.cost) ⊔ (a + m.cost)
  have pl : a + l.cost ≤ c := le_sup_left
  have pm : a + m.cost ≤ c := le_sup_right
  let i' := -v.get c
  let i'' := -v.get (c + m.cost)
  have ha : v.get a = -i := v.get_single _
  have hc : v.get c = -i' := (neg_neg _).symm
  have hd : v.get (c + m.cost) = -i'' := (neg_neg _).symm

  let j'' : W.Depth := Ctrl.const _ stop
  let j' := j'' - i'' + i'
  let j := j'' - i'' + i
  have len : j-i = j'-i' := by simp only [j,j',add_sub_cancel_right]
  have len' : j'-i' = j''-i'' := add_sub_cancel_right _ _
  have le : j'' ≤ j' := by
    have le : i'' ≤ i' := neg_le_neg (v.get_mono (m.le_more c))
    exact (sub_add_cancel j'' i'').ge.trans (add_le_add_right le _)

  obtain ⟨_,_,sq,f,g⟩ := lift pl pm ha hc len
  obtain ⟨_,ta,left⟩ := l.through_onR v pl ha hc len
  obtain ⟨_,tc,right⟩ := m.through_onR v pm ha hc len
  have factor := m.further v pm len len'
    (u.wireBox.refines_mark v (m.le_more c) hc hd le)
  have := m.gateR v pm len
  have eq := sq.checked_via ta tc inferInstance factor

  have more := u.records.onR_tr v j' j'' hc hd (m.le_more c) le
  have G' := (g.comp more).congr (fun _ => Category.comp_id _) rfl
  have right' := (right.comp more).congr (fun _ => Category.comp_id _) rfl
  have path := (left.comp G').congr (fun _ => rfl) eq
  have path' := f.comp right'
  exact ⟨i'' k,j k,path.start k,path.stop k,path'.start k,path'.stop k,
    (path.onB.lifts k).symm.trans (path'.onB.lifts k)⟩

end

variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {A : Primary} {c : W.α → ℝ}
variable {x : p.Lays (fun i => (X i).prim A (c i))}
variable {y : q.Lays (fun i => (Y i).prim A (c i))}
variable {z : p.Lays (fun i => (X i).betti A.obj)}
variable {u : q.Lays (fun i => (Y i).betti A.obj)}
variable (l : W.BranchPose x y b) (m : W.BranchPose z u b)

private lemma square_flash {a d} (pl : a + l.cost ≤ d) (pm : a + m.cost ≤ d)
    {t t'} (len : t = t') :
    (l.passR W.north pl len).zig.Sq (m.passR W.north pm len).zig
      (x.frostR z W.north a t (p.flashOut A c (W.span t)))
      (y.frostR u W.north d t' (q.flashOut A c (W.span t'))) := by
  subst t'
  have h := l.passR W.north pl (Eq.refl t)
  have k := m.passR W.north pm (Eq.refl t)
  let f := p.flashOut A c (W.span t)
  let g := q.flashOut A c (W.span t)
  have eq (i) : (f i).box = (g i).box := by
    unfold f g Pose.flashOut
    rw [l.root]

  have sub : y.frost W.north t ⊆ x.frost W.north t := by
    rw [frost,frost,l.root]
    exact List.cons_subset_cons _ l.box_subset
  have flap : Tray.Flap h.project k.project
      (x.frostSat z W.north t f)
      (y.frostSat u W.north t g) :=
    Tray.Flap.realize (u := x.box.w) (v := z.box.w) (w := y.box.w) (t := u.box.w)
      h.project k.project
      (x.frost_has (x.flashOut_pin t)) (y.frost_has (y.flashOut_pin t)) rfl sub eq
  exact h.glide k (l.needle_eq m (fun _ => ⟨rfl,rfl⟩))
    (x.frostSat z W.north t f)
    (y.frostSat u W.north t g)
    (y.frostSat u W.north t g)
    (x.same_top z a) (y.same_top u d) flap.square (fun _ _ _ _ => rfl)

open Ribbon

include l m in
lemma twirl_flash (i) :
    (remove C ((X i).prim A (c i)) ((Y i).prim A (c i)) (b i)).localMap (.infinite ratInf) ≫
        bres C ((Y i).prim A (c i)) ((Y i).betti A.obj) =
      bres C ((X i).prim A (c i)) ((X i).betti A.obj) ≫
        (remove C ((X i).betti A.obj) ((Y i).betti A.obj) (b i)).localMap (.infinite ratInf) :=
  l.twirl m W.north (F := fun _ => bres ..) (G := fun _ => bres ..)
    (fun pl pm => fun ha hc len => ⟨_,_,l.square_flash m pl pm len,
      x.onR_bettiOut z _ ha,y.onR_bettiOut u _ hc⟩) i

end BSD.P4.WX.BranchPose

namespace BSD.P4.Branch

open Ribbon P2 _root_.CategoryTheory CategoryTheory

variable {C : Context} {b : Branch} {X Y : Ribbon}

lemma Run.twirl (h : b.Run C X Y) (A c) :
    (remove C (X.prim A c) (Y.prim A c) b).localMap (.infinite ratInf) ≫
        bres C (Y.prim A c) (Y.betti A.obj) =
      bres C (X.prim A c) (X.betti A.obj) ≫
        (remove C (X.betti A.obj) (Y.betti A.obj) b).localMap (.infinite ratInf) := by
  obtain ⟨W,i,g⟩ := h.src.block.exists_cover
  obtain ⟨p,q,x,y,_⟩ := h.position g
  have : Nonempty W.α := ⟨i⟩
  have := g.one
  have light := W.b.light_finite
  have xa : p.Lays (fun _ => X.prim A c) := x.tag (.const ..) (.inl light)
  have xd : p.Lays (fun _ => X.betti A.obj) := x.tag (.const ..) (.inl light)
  have ya : q.Lays (fun _ => Y.prim A c) := y.tag (.const ..) (.inl light)
  have yd : q.Lays (fun _ => Y.betti A.obj) := y.tag (.const ..) (.inl light)
  obtain ⟨l⟩ := xa.branchPose ya (fun _ => (h.tag _).toFits) i
  obtain ⟨m⟩ := xd.branchPose yd (fun _ => (h.tag _).toFits) i
  exact l.twirl_flash m i

end BSD.P4.Branch

end OAI.NumberTheory.BirchSwinnertonDyer
