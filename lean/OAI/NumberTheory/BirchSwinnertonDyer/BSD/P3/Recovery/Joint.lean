module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pro

/-!
# Joint primitive recovery
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)}

/-!
## The object of pairs

A parameter in a constant source and a geometric principal primitive.
This object is itself constant. We exhibit it with its sequence:
kernel of the projection is Z⁰ of the principal complex; image is
kernel of the compact class map out of the parameter. This gives
constancy by kernels/extensions (in one go by a five lemma on the
duplication map), using constancy of geometric compact groups.
-/

section

variable {v : Place ℚ}

section
variable {K : CochainComplex (Book C) ℤ} {N : Book C}

open scoped ZeroObject
local notation "Small" => Pro.const.essImage

private lemma small_pull {U V W X T : Book C}
    {a : U ⟶ V} {b : V ⟶ W} {c : W ⟶ X}
    [Mono a] (e : ExactPair a b) (k : ExactPair b c)
    {p : T ⟶ V} {q : T ⟶ N} {g : N ⟶ W} (r : IsPullback p q b g)
    (u : Small U) (x : Small X) (n : Small N) :
    Small T := by
  let j := r.lift a 0 (by rw [e.zero,zero_comp])
  have comm : j ≫ p = a := r.lift_fst ..
  have : Mono (j ≫ p) := by rw [comm]; infer_instance
  have := mono_of_mono j p
  refine Pro.constant_five
    (a:=(0 : 0 ⟶ U)) (b:=j) (c:=q) (d:=g ≫ c)
    ⟨zero_comp,(ShortComplex.exact_iff_mono _ rfl).mpr this⟩
    ⟨r.lift_snd .., (exact_mk_iff ..).mpr ?_⟩
    ⟨by rw [← r.w_assoc,k.zero,comp_zero], (exact_mk_iff ..).mpr ?_⟩
    (Pro.constant_zero (isZero_zero _)) u n x
  · intro t h
    obtain ⟨z,hz⟩ := (exact_mk_iff ..).mp e.exact (ap p t)
      (by rw [← ap_comp,r.w,ap_comp,h,map_zero])
    exact ⟨z,r.el_ext (by rw [← ap_comp,comm,hz]) (by rw [← ap_comp,r.lift_snd,ap_zero,h])⟩
  · intro z h
    obtain ⟨v,hv⟩ := (exact_mk_iff ..).mp k.exact (ap g z) (by rwa [← ap_comp])
    obtain ⟨t,_,ht⟩ := r.ex_el v z hv
    exact ⟨t,ht⟩

private lemma pairs
    (c : Small (K.cycles 0)) (h : Small (K.homology 1)) (n : Small N)
    (g : N ⟶ K.X 1) (k : g ≫ K.d 1 2 = 0) :
    ∃ (T : Book C) (_ : Small T) (p : T ⟶ N) (q : T ⟶ K.X 0),
      ∀ a x, ap g a + ap (K.d 0 1) x = 0 ↔ ∃ t, ap p t = a ∧ ap q t = x := by
  let b := K.toCycles 0 1
  let f := -K.liftCycles g 2 (by simp) k
  have e : ExactPair (K.iCycles 0) b := by
    rw [← exactPair_comp_mono_iff (K.iCycles 1), K.toCycles_i]
    exact ExactPair.of_isKernel _ (K.cyclesIsKernel 0 1 (by simp))
  have r := IsPullback.of_hasPullback b f
  refine ⟨pullback b f, small_pull e
    (.of_isCokernel _ (K.homologyIsCokernel 0 1 (by simp))) r c h n,
    pullback.snd b f, pullback.fst b f, fun a x => ?_⟩
  have fw : f ≫ K.iCycles 1 = -g := by rw [Preadditive.neg_comp,K.liftCycles_i]
  rw [← neg_eq_iff_add_eq_zero, ← ap_neg, ← fw, ← K.toCycles_i 0 1,
    ap_comp,ap_comp,(injective_ap (K.iCycles 1)).eq_iff]
  exact ⟨r.flip.ex_el a x, by
    rintro ⟨_,rfl,rfl⟩; rw [← ap_comp,← r.w,ap_comp]⟩

theorem pairs_constant (size : 4 ≤ B.J.card) (n : Small N)
    (g : N ⟶ (Host D B.J M).X 1) (k : ∀ a, IsCycle (Host D B.J M) 1 (ap g a)) :
    ∃ (T : Book C) (_ : Small T) (p : T ⟶ N) (q : T ⟶ (Pack D B.J M).X 0),
      ∀ a x, Solves (quot D B.J M) (ap g a) x ↔ ∃ t, ap p t = a ∧ ap q t = x := by
  simp only [Solves,← ap_comp]
  let X := (rational S).M M
  have h := X.stableProY D
  refine pairs ((X.limitY D).constant_cycles_zero h B.live B.size)
    ((X.limitY D).constant h B.live (-1) 1 (by omega)) n _ ?_
  exact ap_ext fun a => by rw [ap_comp,ap_comp,ap_comm,k _ _,map_zero,ap_zero]

end

end


section

variable {i j : B.J} {w : Window}

section
variable (v : Place ℚ)

lemma strike_place (see : Sees (.glob S) F) (i j : B.J)
    (γ) (s : Short (.glob S) w) (z) :
    send (Node.toLaur S v) ((QG S M).edge see i j γ s z) =
      strike i j γ w (ap ((echo D B.J M v).f 1) z) :=
  (loc_side v (B.arc i j see γ s) i j (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) z).symm

private lemma strike_step (f : F ≤ E) (i j : B.J)
    {γ : F.G} {η : E.G} (e : Level.restr f η = γ)
    (c : El ((Laur D B.J M v).X 1)) :
    step (to_piece f e) (strike i j γ w c) = strike i j η w c := by
  rw [← (QL S M v).transmit_fixed (to_piece f e) rfl]
  exact (QL S M v).side_transmit ..

end

lemma view_d (v : PlacesOf S) {i j} (x) :
    view v (ap ((Host D B.J M).d i j) x) = ap ((Laur D B.J M v).d i j) (view v x) :=
  pickup_d ..

lemma recv_d (v : PlacesOf S) {i j} (x) :
    recv v (ap ((Orchestra D M).d i j) x) = ap ((RoomW D M v).d i j) (recv v x) :=
  pickup_d ..

section
variable {c : El ((Host D B.J M).X 1)} {x : El ((Host D B.J M).X 0)}
variable {z : El ((Mer D B.J M).X 1)}

abbrev Rings (z : El ((Mer D B.J M).X 1)) (c x) :=
  ap ((loc D B.J M).f 1) z = c + ap ((Host D B.J M).d 0 1) x

lemma Rings.edge (r : Rings z c x) (v : PlacesOf S)
    (see : Sees (.glob S) F) (h : Through M F)
    (ij : i ≠ j) (γ) (s : Short (.glob S) w) :
    send (Node.toLaur S v) ((QG S M).edge see i j γ s z) =
      strike i j γ w (view v c) +
        (coeff (h.twist γ) (step (tip ij) (ray v j x)) - step (ltoe ..) (ray v i x)) := by
  rw [strike_place, ← view_loc,r,map_add,map_add,view_d]
  exact congrArg (_ + ·) ((h.mark_local v).edge_d ij ..)

lemma Rings.regular (r : Rings z c x)
    (t : ∀ v i, Deep 0 (ray v i x))
    (see : Sees (.glob S) F) (h : Through M F)
    (ij : i ≠ j) (γ) (s : Short (.glob S) w)
    {D' : Sheet C} (d : D ≤ D')
    (deep : ∀ v, Deep 0 (grow d (strike i j γ w (view v c)))) :
    Regular (grow d ((QG S M).edge see i j γ s z)) := by
  intro v hv
  rw [← grow_send, r.edge ⟨v,hv⟩ see h ij γ s,map_add]
  exact (deep ⟨v,hv⟩).add ((Deep.sub (((t ⟨v,hv⟩ j).step _).coeff _) ((t ⟨v,hv⟩ i).step _)).grow d)

end

abbrev Score (D : Sheet C) (M : FRep (GalS ℚ S)) (E : Level) :=
  PlacesOf S → E.G → Thread D M.ab

/-- Arithmetic term with values at fine colors,
regular on the entire coarse arc. -/
structure Clear (B : Block C) (F E : Level) (L : ℝ)
    (c : El ((Orchestra D M).X 1)) (a : Score D M E) : Prop where
  cycle : IsCycle (Orchestra D M) 1 c
  heard (v) : Heard 1 (recv v c)
  readout v g h : read 1 ![g,h] (recv v c) = a v (color E g h)
  one v : a v 1 = 0
  deep (v : PlacesOf S) {i j : B.J} (ij : i ≠ j) (γ : F.G) {w} (s : Span L w) :
    Deep 0 (strike i j γ w (ap ((sing D B.J M v).f 1) (recv v c)))

variable {L : ℝ}

lemma clear_zero : Clear B F E L (D:=D) (M:=M) 0 (fun _ _ => 0) where
  cycle := isCycle_zero _ _
  heard _ := by rw [map_zero]; exact supported_zero _
  readout _ _ _ := by rw [map_zero,map_zero]
  one _ := rfl
  deep _ _ _ _ _ _ _ := by simp only [map_zero]; exact deep_zero

lemma Clear.meets {c : El ((Orchestra D M).X 1)} {a : Score D M E}
    (m : Clear B F E L c a)
    {z : El ((Mer D B.J M).X 1)} {x} {v₀ : PlacesOf S}
    (t : Tuned (B:=B) E v₀ x)
    (r : Rings z (ap ((plays D B.J M).f 1) c) x)
    (see : Sees (.glob S) F) (h : Through M F)
    (le : L ≤ Node.reach S) (f : F ≤ E)
    (ij : i ≠ j) (γ) (s : Span L w) :
    Meets (V:=fun v : PlacesOf S => v.val) f ij (h.twist γ) a
      (fun v i => ray v i x) ((QG S M).edge see i j γ (s.reached le) z) where
  reg := by
    simpa only [grow_rfl] using r.regular t.deep see h ij γ (s.reached le) le_rfl
      (fun v => by rw [grow_rfl,view_plays]; exact m.deep v ij γ s)
  piece v η e := by
    rw [r.edge v see h ij, view_plays,map_add,map_sub,strike_step _ f _ _ e,
      ← coeff_step,step_step,step_step,
      verse_tap (m.heard v) (m.cycle.map ((row D M).π v))
        (a v) (m.readout v) ij,add_sub_assoc]

end


section

variable {L : ℝ} {v₀ : PlacesOf S}

abbrev Music := fun (D : Sheet C) (M : FRep (GalS ℚ S)) (E : Level) =>
  ∀ v : PlacesOf S, Cell E v → Thread D M.ab

private def Voices (y : El ((Orchestra D M).X 0)) (b : Music D M E) :=
  (∀ v, Heard 0 (recv v y)) ∧ ∀ v g, read 0 ![g] (recv v y) = b v (cell E v g)

private lemma voices (b : Music D M E) :
    ∃ y, Voices y b := by
  choose x k s using fun v => assign_read (b v)
  obtain ⟨y,hy⟩ := pickup_all (row D M) x
  exact ⟨y,fun v => (hy v).symm ▸ k v, fun v => (hy v).symm ▸ s v⟩

variable {y : El ((Orchestra D M).X 0)} {b : Music D M E}

private lemma Voices.spot_ray (u : Voices y b) (v : PlacesOf S) (w : Cell E v) (i : B.J) :
    spot w (ray v i (ap ((plays D B.J M).f 0) y)) =
      spot w (tap _ (b v w)) := by
  obtain ⟨g,rfl⟩ := cell_surjective E v w
  have f : Resolves E (recv v y) := fun _ _ e => by dsimp only; erw [u.2,u.2,e]
  erw [ray_plays,vertex_spot (u.1 v) f,u.2]

private lemma Voices.solve (u : Voices y b)
    (f : F ≤ E) (see : Sees (.glob S) F) (h : Through M F)
    {c : El ((Orchestra D M).X 1)} {a : Score D M E}
    (m : Clear B F E L c a)
    (r : F.G → Thread D M.ab)
    (k : ∀ v w η γ, Level.restr f η = γ →
      r γ = a v η + dye (h.twist γ) (b v (turn η w)) - b v w) :
    Solves (wq D M) c (ap ((wq D M).f 0) y) := by
  obtain ⟨x,kx⟩ := relative_read see r
  refine (solves_local (padSES D M)).mpr ⟨x,pickup_ext (row D M) fun v => ?_⟩
  change recv v _ = recv v _
  rw [recv_wLoc,map_add,recv_d]
  apply sub_eq_zero.mp
  apply read_zero1
  · exact (kx v).1.sub ((m.heard v).add ((u.1 v).map ((RoomAt M v).d 0 1)))
  · intro g g'
    rw [map_sub,map_add,(kx v).2,read_d0]
    erw [m.readout v g g', u.2 v g', u.2 v g]
    rw [← color,
      k v (cell E v g) _ _ (restr_color f g g'),turn_color,h.twist_color,
      add_sub_assoc,sub_self]

structure Lifted (E : Level) (v₀ : PlacesOf S) (c : El ((Orchestra D M).X 1))
    (x : El ((Pack D B.J M).X 0)) (y : El ((Orchestra D M).X 0)) : Prop where
  heard (v) : Heard 0 (recv v y)
  zero (i : B.J) :
    spot (cell E v₀ 1) (ray v₀ i (ap ((plays D B.J M).f 0) y)) = 0
  solves : Solves (wq D M) c (ap ((wq D M).f 0) y)
  played : ap ((quot D B.J M).f 0) (ap ((plays D B.J M).f 0) y) = x

structure Repertoire (B : Block C) (M : FRep (GalS ℚ S)) (F : Level) (L : ℝ) : Prop where
  size : 4 ≤ B.J.card
  see : Sees (.glob S) F
  through : Through M F
  le : L ≤ Node.reach S
  tone : Tone C F L

private lemma together {T : Book C} (co : Pro.const.essImage T)
    (rep : Repertoire B M F L) (f : F ≤ E)
    (c : El T → El ((Orchestra D M).X 1)) (a : El T → Score D M E)
    (m : ∀ t, Clear B F E L (c t) (a t))
    (ly : T ⟶ (Host D B.J M).X 0)
    (hy : ∀ t, Tuned (B:=B) E v₀ (ap ly t))
    (sol : ∀ t, Solves (quot D B.J M) (ap ((plays D B.J M).f 1) (c t))
      (ap ((quot D B.J M).f 0) (ap ly t)))
    (t : El T) :
    ∃ y, Lifted (B:=B) E v₀ (c t) (ap ((quot D B.J M).f 0) (ap ly t)) y := by
  let drumbeat v i := ly ≫ drum D M v i
  have beat v i t : ap (drumbeat v i) t = ray v i (ap ly t) := by rw [ap_comp,ap_drum]
  have str : Strikes (B:=B) (V:=fun v : PlacesOf S => v.val)
      rep.see rep.le f rep.through.twist (v₀:=v₀) (cell E v₀ 1) drumbeat a := by
    constructor
    · intro t v i; rw [beat]; exact (hy t).deep v i
    · intro t i; rw [beat]; exact (hy t).blank i
    · exact fun t v => (m t).one v
    · intro t i j ij γ w s
      obtain ⟨z,k⟩ := (solves_local (packSES D B.J M)).mp (sol t)
      simp_rw [beat]
      exact ⟨_,(m t).meets (hy t) k rep.see rep.through rep.le f ij γ s⟩
  obtain ⟨b,zero,hit,readings⟩ := str.recover rep.tone co rep.through.twist_one
  obtain ⟨r,k⟩ := readings t
  obtain ⟨y,u⟩ := voices (M:=M) (fun v w => ap (b v w) t)
  refine ⟨y, u.1, ?_, u.solve f rep.see rep.through (m t) r k, ?_⟩
  · intro i
    rw [u.spot_ray, zero, ap_zero,map_zero,map_zero]
  · congr 1
    refine ray_ext (B:=B) fun v i => spot_ext E fun w => ?_
    rw [u.spot_ray,← beat,hit]

/-- Joint primitive recovery from a constant source of arithmetic terms. -/
theorem joint {N : Book C} (co : Pro.const.essImage N)
    (rep : Repertoire B M F L) (f : F ≤ E)
    (c : N ⟶ (Orchestra D M).X 1)
    (m : ∀ n, ∃ a, Clear B F E L (ap c n) a)
    (v₀ : PlacesOf S) (n) (x)
    (sol : Solves (quot D B.J M) (ap ((plays D B.J M).f 1) (ap c n)) x) :
    ∃ y, Lifted (B:=B) E v₀ (ap c n) x y := by
  choose a ha using m
  obtain ⟨T,ct,p,q,h⟩ := pairs_constant rep.size co (c ≫ (plays D B.J M).f 1)
    (fun n => by rw [ap_comp]; exact (ha n).cycle.map _)
  simp only [ap_comp] at h
  obtain ⟨t,rfl,rfl⟩ := (h n x).mp sol
  obtain ⟨l,k⟩ := tune B D M E v₀
  have eq u : ap ((quot D B.J M).f 0) (ap (q ≫ l) u) = ap q u := by rw [ap_comp,(k _).2]
  rw [← eq]
  exact together ct rep f (fun u => ap c (ap p u)) (a ∘ (ap p)) (fun _ => ha _) (q ≫ l)
    (fun u => by rw [ap_comp]; exact (k _).1)
    (fun u => by rw [eq]; exact (h ..).mpr ⟨u,rfl,rfl⟩) t

theorem Repertoire.joint_zero (rep : Repertoire B M F L) (v₀ : PlacesOf S)
    {x} (hx : IsCycle (Pack D B.J M) 0 x) :
    ∃ y, Lifted (B:=B) F v₀ 0 x y := by
  simpa only [ap_zero] using joint (D:=D) (N:=Wire D M.ab)
    ⟨_,⟨Iso.refl _⟩⟩ rep le_rfl 0 (fun _ => by rw [ap_zero]; exact ⟨_,clear_zero⟩)
    v₀ 0 x (by rw [ap_zero,map_zero]; exact solves_zero.mpr hx)

lemma Repertoire.epi_compact_one (rep : Repertoire B M F L) (D : Sheet C) :
    Epi ((rational S).alpha D B.J M 1) := by
  rw [epi_peek _ _ _ 0 1 (by decide),epi_homologyMap_iff]
  intro x hx
  obtain ⟨y,hy⟩ := rep.joint_zero (SPlace.ratEquiv S none) hx
  refine ⟨_,solves_zero.mp hy.solves,?_⟩
  rw [← ap_square (plays_quot ..),hy.played,sub_self]
  exact isClass_zero ..

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
