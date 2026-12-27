module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Write
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.PrefixAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.Parts

/-!
# Local/global posts, legs, evaluating cochains
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

/-! ## The local and global posts and their legs -/

section

/-! ## Levels for global coefficients -/

variable {n : Node} {S : Horizon} {F : Level} {C : Context}

abbrev QG (S : Horizon) (M : FRep (GalS ℚ S)) : Post (.glob S) :=
  ⟨(rational S).M M,rfl⟩

abbrev QL (S : Horizon) (M : FRep (GalS ℚ S)) (v : Place ℚ) : Post (.laur v) :=
  ⟨(rational S).L M v,rfl⟩

def Through (M : FRep (GalS ℚ S)) (F : Level) :=
  Function.FactorsThrough (M.spin ∘ GalS.proj ℚ S) F.res

lemma through_exists (M : FRep (GalS ℚ S)) : ∃ F, Through M F :=
  lc_level (M.lc_spin.comp_continuous (GalS.proj ℚ S).continuous)

variable {M : FRep (GalS ℚ S)}

namespace Through

variable (h : Through M F)

def twist (_h : Through M F) (γ : F.G) : M.ab ⟶ M.ab :=
  M.spin (GalS.proj ℚ S (Function.invFun F.res γ⁻¹))

lemma twist_res (g : G) :
    h.twist (F.res g) = M.spin ((GalS.proj ℚ S g)⁻¹) := by
  rw [← map_inv]
  exact h ((Function.rightInverse_invFun F.surjective_res _).trans (map_inv _ _).symm)

lemma twist_one : h.twist 1 = 𝟙 _ := by simpa using h.twist_res 1

lemma mark : (QG S M).Mark h.twist := by
  intro I j i hj hi p
  rw [twist_res, ← map_inv, mul_inv_rev,inv_inv]
  exact rational.glob_turn _ hj hi p

lemma mark_local (v) : (QL S M v).Mark h.twist := by
  intro I j i hj hi p
  rw [twist_res, ← map_inv, mul_inv_rev,inv_inv]
  exact rational.laur_turn _ v hj hi p

end Through

variable {B : Block C} {D : Sheet C}

lemma loc_vert (v : Place ℚ) (i : B.J) (x) :
    (QL S M v).vert i (ap (((rational S).locAt D B.J M v).f 0) x) =
      send (Node.toLaur S v) ((QG S M).vert i x) :=
  ((QG S M).vert_route (QL S M v) _ ((rational S).locRoute_matched M v) i x).trans
    (coeff_id _)

lemma loc_side (v : Place ℚ) (a : Wheel C (.glob S)) (i j : B.J) (hi hj) (x) :
    (QL S M v).side (a.up (Node.toLaur S v)) i j hi hj
      (ap (((rational S).locAt D B.J M v).f 1) x) =
      send (Node.toLaur S v) ((QG S M).side a i j hi hj x) :=
  ((QG S M).side_route (QL S M v) _ ((rational S).locRoute_matched M v) a i j hi hj x).trans
    (coeff_id _)

/-! ## Notation for FM projections -/

section
variable {I X : Type*} [Category* X] [Abelian X]
variable {Y : I → CochainComplex X ℤ} {A : CochainComplex X ℤ}
variable (p : SharedCat.Parts Y A) {i j : ℤ}

def pickup (v : I) : El (A.X i) →ₗ[R X] El ((Y v).X i) :=
  ap ((p.π v).f i)

lemma pickup_ext {x y : El (A.X i)} (h : ∀ v, pickup p v x = pickup p v y) : x = y :=
  (p.map (eval X _ i)).coord_ext h

lemma pickup_all (x : ∀ v, El ((Y v).X i)) :
    ∃ y, ∀ v, pickup p v y = x v :=
  ⟨_,fun v => (p.map (eval X _ i)).ap_π_symm v x⟩

lemma pickup_ι (v : I) (x) :
    pickup p v (ap ((p.ι v).f i) x) = x := by
  rw [pickup, ← ap_comp, ← comp_f, p.ι_π, id_f, ap_id]

lemma pickup_ne {v w : I} (ne : v ≠ w) (x) :
    pickup p w (ap ((p.ι v).f i) x) = 0 := by
  rw [pickup, ← ap_comp, ← comp_f, p.ι_π_ne ne, zero_f_apply, ap_zero]

lemma pickup_d (v : I) (x) :
    pickup p v (ap (A.d i j) x) =
      ap ((Y v).d i j) (pickup p v x) :=
  (ap_comm ..).symm

end

section
variable (D : Sheet C) (J : Finset ℝ) (M : FRep (GalS ℚ S))

abbrev Orchestra := D.CW.obj (Table M)
abbrev row := (Listens M).map D.CW
abbrev sing (v) : RoomW D M v ⟶ Laur D J M v := (rational S).laurentEval D J M v
abbrev echo (v) := (rational S).locAt D J M v

variable {D J M} {i : ℤ}

abbrev recv (v : PlacesOf S) :
    El ((Orchestra D M).X i) →ₗ[R (Book C)] El ((RoomW D M v).X i) :=
  pickup (row D M) v

abbrev view (v : PlacesOf S) :
    El ((Host D J M).X i) →ₗ[R (Book C)] El ((Laur D J M v).X i) :=
  pickup (Seats D J M) v

lemma view_loc (v : PlacesOf S) (x) :
    view v (ap ((loc D J M).f i) x) = ap ((echo D J M v).f i) x := by
  rw [view, pickup, ← ap_comp, ← comp_f,loc,Seats,Atlas.loc_π]

lemma recv_wLoc (v : PlacesOf S) (x) :
    recv v (ap ((wLoc D M).f i) x) = ap ((atRoom D M v).f i) x := by
  rw [recv,pickup, ← ap_comp, ← comp_f]
  erw [← D.CW.map_comp,arLoc_π]

lemma view_plays (v : PlacesOf S) (x) :
    view v (ap ((plays D J M).f i) x) = ap ((sing D J M v).f i) (recv v x) :=
  ap_square ((rational S).placesEval_π D J M v) i x

end

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

/-- Entry at one vertex of one Laurent completion. -/
abbrev ray (v : PlacesOf S) (i : B.J) :
    El ((Host D B.J M).X 0) →ₗ[R (Book C)] Val D (B.vertex (n:=.laur v) i) M.ab :=
  ((QL S M v).vert i).comp (view v)

lemma ray_loc (v : PlacesOf S) (i : B.J) (x) :
    ray v i (ap ((loc D B.J M).f 0) x) =
      send (Node.toLaur S v) ((QG S M).vert i x) := by
  rw [ray, LinearMap.comp_apply,view_loc]
  exact loc_vert v i x

lemma ray_plays (v : PlacesOf S) (i : B.J) (x) :
    ray v i (ap ((plays D B.J M).f 0) x) =
      (QL S M v).vert i (ap ((sing D B.J M v).f 0) (recv v x)) := by
  rw [ray, LinearMap.comp_apply,view_plays]

lemma ray_ext {x y : El ((Host D B.J M).X 0)}
    (h : ∀ (v : PlacesOf S) (i : B.J), ray v i x = ray v i y) :
    x = y :=
  pickup_ext (Seats D B.J M) fun v => (QL S M v).vert_ext (h v)

/-- Color at the leaf end versus root. -/
def color (F : Level) (g h : G) : F.G := F.res (h*g⁻¹)

lemma color_mul (F : Level) (g h k : G) :
    color F h k * color F g h = color F g k := by
  unfold color
  rw [← map_mul]
  group

lemma turn_color (F : Level) (v) (g h) :
    turn (color F g h) (cell F v g) = cell F v h := by
  rw [color,← cell_mul,inv_mul_cancel_right]

lemma restr_color {E : Level} (f : F ≤ E) (g h) :
    Level.restr f (color E g h) = color F g h := by simp [color]

namespace Through

variable (h : Through M F)

lemma twist_color (g k : G) :
    h.twist (color F g k) = shift M (g*k⁻¹) := by
  rw [color,twist_res,← map_inv,mul_inv_rev,inv_inv]; rfl

lemma twist_mul (γ η) : h.twist η ≫ h.twist γ = h.twist (η*γ) := by
  obtain ⟨g,rfl⟩ := F.surjective_res γ
  obtain ⟨k,rfl⟩ := F.surjective_res η
  rw [← map_mul,twist_res,twist_res,twist_res,map_mul,mul_inv_rev,FRep.spin_mul]

end Through

end

/-! ## Evaluating cochains at vertices and arcs -/

section

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)} {v : Place ℚ}

private lemma listen {I : Finset ℝ} {i : ℝ} {n : ℕ} {e : Fin (n+1) → ℝ}
    (hi : i ∈ I) (he : ∀ k, e k ∈ I) (p : Paint) :
    (QL S M v).X.listen I i e p = char M v n (p i) (p ∘ e) :=
  (QL S M v).X.listen_tags hi he (ratLaur_tags ..)

/-! ## Vertices -/

section
variable {x : El ((RoomW D M v).X 0)}

lemma vertex_spot (hx : Heard 0 x) (f : Resolves F x) (i : B.J) (g) :
    spot (cell F v g) ((QL S M v).vert i (ap ((sing D B.J M v).f 0) x)) =
      spot (cell F v g) (tap _ (read 0 ![g] x)) := by
  obtain ⟨A,_,z,a,d,rfl⟩ := hx.detect
  refine Eq.trans (congrArg (spot (cell F v g)) ((QL S M v).vert_eval i a z)) ?_
  rw [read_make]
  refine spot_emit ?_ (a ≫ glyph M v 0 ![g]) ?_ z
  · intro y
    exact (QL S M v).X.label_listen (Finset.mem_singleton_self _)
      (fun _ => Finset.mem_singleton_self _) (a y)
  · intro p _ e
    rw [listen (Finset.mem_singleton_self _) (fun _ => Finset.mem_singleton_self _),
      show p ∘ (fun _ : Fin (0+1) => i.val) = ![p i] from funext fun k => by fin_cases k; rfl]
    apply d.eq
    exact (read_make 0 a z ![p i]).symm.trans ((f e).trans (read_make ..))

lemma vertex_deep (hx : Heard 0 x) (i : B.J) :
    Deep 0 ((QL S M v).vert i (ap ((sing D B.J M v).f 0) x)) := by
  obtain ⟨F,f⟩ := (eventually_resolves hx).exists
  refine deep_of_spot F fun w => ?_
  obtain ⟨g,rfl⟩ := cell_surjective F v w
  rw [vertex_spot hx f]
  exact deep_spot_tap ..

lemma vertex_zero (hx : Heard 0 x)
    (h : ap ((sing D B.J M v).f 0) x = 0) : x = 0 := by
  obtain ⟨F,f⟩ := (eventually_resolves hx).exists
  obtain ⟨i⟩ := B.nonempty
  refine read_zero0 hx fun g => blank_tap (cell F v g) i _ ?_
  rw [Blank, ← vertex_spot hx f,h,map_zero,map_zero]
  exact deep_zero

end

/-! ## Arcs -/

variable {i j : B.J}
variable {A : ModuleCat.{0} ℤ}

private def verse (f : A ⟶ (RoomAt M v).X 1) (i j k : ℝ)
    (p : Paint) : A ⟶ M.ab.obj :=
  f ≫ char M v 1 (p k) ![p i,p j]

private lemma verse_def (f : A ⟶ (RoomAt M v).X 1) {I : Finset ℝ}
    {i j k} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (p) :
    verse f i j k p = f ≫ (QL S M v).X.listen (j:=1) I k ![i,j] p := by
  rw [verse,listen hk (by intro n; fin_cases n; exact hi; exact hj),
    show p ∘ ![i,j] = ![p i,p j] from funext fun n => by fin_cases n <;> rfl]

private lemma verse_label (f : A ⟶ (RoomAt M v).X 1)
    {I : Finset ℝ} {i j k} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (x : A) :
    (Node.laur v).Label I (fun p => verse f i j k p x) := by
  simp_rw [verse_def _ hi hj hk]
  exact (QL S M v).X.label_listen hk (by intro n; fin_cases n; exact hi; exact hj) (f x)

private lemma verse_eval_of_lt (a : Wheel C (.laur v))
    (f : A ⟶ (RoomAt M v).X 1)
    (x : El (D.PW.obj A)) (ji : j < i) (hi hj) :
    (QL S M v).side a i j hi hj (ap ((sing D B.J M v).f 1) (ap (D.PW.map f) x)) =
      pap (D.emit a M.ab (verse f i j a.val.root)) x := by
  rw [funext (verse_def f hi hj a.val.root_mem)]
  exact (QL S M v).side_emit a ji hi hj f x

private lemma verse_eval (a : Wheel C (.laur v))
    (f : A ⟶ (RoomAt M v).X 1) (hf : f ≫ (RoomAt M v).d 1 2 = 0)
    (x : El (D.PW.obj A)) (ij : i ≠ j) (hi hj) :
    (QL S M v).side a i j hi hj (ap ((sing D B.J M v).f 1) (ap (D.PW.map f) x)) =
      pap (D.emit a M.ab (verse f i j a.val.root)) x := by
  obtain lt|lt := lt_or_gt_of_ne ij.symm
  · exact verse_eval_of_lt a f x lt hi hj
  rw [Post.side_swap,verse_eval_of_lt a f x lt]
  apply neg_eq_of_add_eq_zero_left
  have e : (fun p => verse f i j a.val.root p + verse f j i a.val.root p) =
      (fun _ => 0) :=
    funext fun _ => by rw [verse, verse,char_reverse f hf,neg_add_cancel]
  rw [← pap_add, ← D.emit_add a (verse_label f hi hj a.val.root_mem)
    (verse_label f hj hi a.val.root_mem),e,D.emit_const, D.W.map_zero, zero_comp, pap_zero]

abbrev strike (i j : B.J) (γ : F.G) (w : Window) :=
  (QL S M v).edge (D:=D) sees_local i j γ (short_local (w:=w))

lemma verse_tap {x : El ((RoomW D M v).X 1)}
    (hx : Heard 1 x) (c : IsCycle _ 1 x)
    (r : F.G → Thread D M.ab)
    (readout : ∀ g h, read 1 ![g,h] x = r (color F g h))
    (ij : i ≠ j) (γ) (w : Window) :
    strike i j γ w (ap ((sing D B.J M v).f 1) x) = tap _ (r γ) := by
  obtain ⟨A,_,z,f,d,rfl⟩ := hx.detect
  have hf : f ≫ (RoomAt M v).d 1 2 = 0 :=
    d _ (by rw [D.PW.map_comp,ap_comp]; exact c _)
  rw [strike,Post.edge,verse_eval _ f hf z ij]
  obtain ⟨h,rfl⟩ := F.surjective_res γ
  let m := f ≫ glyph M v 1 ![1,h]
  have k : ap (D.PW.map m) z = r (F.res h) := by
    rw [← read_make,readout,color,inv_one,mul_one]
  rw [D.emit_ext _ _ (g:=fun _ => m), Sheet.emit_const,pap_comp, ← k]
  · rfl
  · exact fun _ => .const _
  · intro p hp
    refine d.eq ((read_make 1 f z ![p i, p j]).symm.trans ?_)
    rw [readout,color,good_single (different ij) hp,k]
  · exact verse_label f (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self ..)

section
variable {N : FAb}

def lyric (f : N.obj ⟶ (RoomAt M v).X 1)
    (i j : ℝ) (p : Paint) : N ⟶ M.ab :=
  ⟨f ≫ glyph M v 1 ![p i,p j]⟩

lemma lyric_label (f : N.obj ⟶ (RoomAt M v).X 1)
    {i j : ℝ} :
    (Node.laur v).Label {i,j} (lyric f i j) := by
  have L (x) : (Node.laur v).Label {i,j} (fun p => (lyric f i j p).hom x) :=
    verse_label f (i:=i) (j:=j) (k:=i) (by simp) (by simp) (by simp) x
  constructor
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
    filter_upwards [Filter.eventually_all.mpr (fun x =>
      (IsLocallyConstant.iff_eventually_eq _).mp (L x).lc p)] with q h
    exact FAb.hom_ext h
  · exact fun r => FAb.hom_ext fun x => (L x).eq_of r

lemma lyric_song (f : N.obj ⟶ (RoomAt M v).X 1)
    (hf : f ≫ (RoomAt M v).d 1 2 = 0) (ij : i ≠ j) (γ : F.G) (w)
    (x : Thread D N) :
    strike i j γ w (ap ((sing D B.J M v).f 1) (ap (D.PW.map f) x)) =
      pap (D.act _ (lyric f i j)) (tap (B.localArc i j γ w) x) := by
  let a := B.localArc (v:=v) i j γ w
  have e := D.emit_act a (f:=fun _ => 𝟙 _) (fun _ => .const _) (lyric_label (i:=i.val) (j:=j.val) f)
  simp only [Category.id_comp,Sheet.emit_const,D.W.map_id] at e
  rw [strike,Post.edge,verse_eval _ f hf x ij,tap, ← pap_comp,e]
  rfl

end

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
