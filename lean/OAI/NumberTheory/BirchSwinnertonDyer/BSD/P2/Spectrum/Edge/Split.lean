module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op}

/-!
# Splitting a signal, and separation

Cost comparison for free transfer and to show that variable
adjunction for splitting preserves the aggregate gap.
-/

variable {J : Type} [Fintype J]

def low (R : Cell d) (h : ℝ) := pack R h ⟨0,h⟩
def fieldVec (j : J) : Vec J := Pi.single j 1

def net (R : J → Cell d) (h : ℝ) : Chart d J :=
  Finset.univ.biUnion fun j => line (fieldVec j) (low (R j) h)

def Cover (R : J → Cell d) :=
  ∀ᵐ x ∂lam d, 0 < x.1 → ∃ j, x ∈ region 0 (R j)

omit [Fintype d] in section

variable {P : Page d} {R : J → Cell d} {h : ℝ}

lemma lc_field (F : J → M.A) (j : J) : lc F (fieldVec j) = F j := by
  simp [lc,fieldVec,Pi.single_apply]

lemma lc_one (F : J → M.A) : lc F 1 = ∑ j, F j := by simp [lc]

lemma field_sum : ∑ j : J, fieldVec j = 1 := by
  ext i; simp [fieldVec,Pi.single_apply]

lemma in_net {j : J} {i} (hi : i ∈ low (R j) h) :
    (fieldVec j,i) ∈ net R h :=
  Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,Finset.mem_image_of_mem _ hi⟩

lemma in_net_run {F : J → M.A} {j : J} {i} (hi : i ∈ low (R j) h) :
    (F j,Item.tag P i) ∈ run (Item.tag P) F (net R h) :=
  lc_field F j ▸ in_run (in_net hi)

lemma base_net : Peak.Base (net R h) 1 h := by
  rw [← field_sum]
  exact Submodule.sum_mem _ (fun _ _ => Peak.base (in_net base_pack))

end

namespace Peak

variable {x : Plane d} {R : J → Cell d} {h a l : ℝ}

/-- Sum mark can raise rank if some coordinate has no active constraint. -/
lemma out_net (j : J) (hq : Quiet (low (R j) h) x l) :
    1 ∉ span 0 (net R h) x l := by
  let p : Vec J →ₗ[ℚ] ℚ := LinearMap.proj j
  have hle : span 0 (net R h) x l ≤ LinearMap.ker p := by
    rw [span_le]
    intro _ hm
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    intro he
    by_cases hj : j = k
    · subst k; exact (hq _ hi he).elim
    change fieldVec k j = 0
    simp [fieldVec,hj]
  exact fun h => one_ne_zero (α := ℚ) (hle h)
lemma due_net (ha : 0 < a) (hr : Cover R) (h : ℝ) (L : Form) :
    due a (net R h) 1 L = due a (line (1 : Vec Unit) (low (∅:Cell d) h)) 1 L := by
  apply integral_congr_ae
  unfold Cover at hr
  filter_upwards [hr] with x hx
  apply integral_congr_ae
  refine ae_of_all _ fun l => ?_
  refine if_congr ?_ rfl rfl
  rw [hit_line one_ne_zero, Hit]
  simp only [sq,zero_mul,add_zero]
  refine and_congr_right fun hx' => and_congr_right fun _ => ?_
  rw [low, quiet_iff _ _ hx']
  simp only [region_empty, hx', Form.level_mk, max_self, neg_zero, zero_mul,zero_add,true_and]
  constructor
  · intro hn
    by_contra! he
    apply hn
    rw [← field_sum]
    exact Submodule.sum_mem _ fun _ _ => mem_span (in_net base_pack) (by simpa [Active])
  · intro hl
    obtain ⟨j,hj⟩ := hx (ha.trans hx')
    apply out_net j
    rw [low,quiet_iff _ _ hj.1]
    exact ⟨hj, by simpa⟩

end Peak

namespace Market

variable {D : Market Op d} {S : Book M d}

/-- Separation, two groups of one signal each.
Wherever the desired mark is active, the mark already present on the
sum is active, and at least one facet is active. -/
theorem transfer {p q : M.A} {P : Page d} {C : Cut d} {h : ℝ} {L : Form}
    (hp : M.aug p = 0) (hq : M.aug q = 0)
    (hbp : (p,base h) ∈ S) (hbq : (q,base h) ∈ S)
    (hl : (p,facet P C) ∈ S) (hr : (q,facet P (-C)) ∈ S)
    (hm : (p+q,mark L) ∈ S) :
    D.Cost S (insert (p,mark L) S) 0 := by
  let F : Bool → M.A := fun b => cond b p q
  let R : Bool → Cell d := fun b => {cond b C (-C)}
  let W := insert (1,.mark L) (net R h)
  have hz : due D.a W (fieldVec true) L = 0 := by
    have ht (x l) : ¬ Peak.Hit D.a 0 W (fieldVec true) L x l := by
      rintro ⟨_,hb,hf⟩
      let T := Peak.span 0 W x l
      apply hf
      rcases le_total C.b (C.u x) with he|he
      · exact Peak.mem_span (Finset.mem_insert_of_mem
          (in_net (facet_pack (show C ∈ R true from Finset.mem_singleton_self _))))
            (by simpa [Peak.Active])
      · have hsum : (1 : Vec Bool) ∈ T := Peak.mem_span (Finset.mem_insert_self ..) hb
        have hfalse : fieldVec false ∈ T :=
          Peak.mem_span (Finset.mem_insert_of_mem
            (in_net (facet_pack (show -C ∈ R false from Finset.mem_singleton_self _))))
              (by simpa [Peak.Active])
        rw [← field_sum,Fintype.sum_bool] at hsum
        exact (T.add_mem_iff_left hfalse).mp hsum
    simp [due,Peak.fee,Peak.delta,ht]
  rw [← hz,show p = lc F (fieldVec true) from (lc_field F true).symm]
  have hb : Peak.Base W (fieldVec true) h :=
    Peak.base (Finset.mem_insert_of_mem (in_net base_pack))
  refine cost_due hb P _ (by rintro (_|_) <;> assumption) fun i hi => local_tap ?_
  rcases Finset.mem_insert.mp hi with rfl|hi
  · dsimp
    rw [lc_one,Fintype.sum_bool]
    exact hm
  obtain ⟨j,_,hi⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  dsimp
  rw [lc_field]
  simp [low,pack,R] at hk
  rcases hk with rfl|rfl <;> cases j <;> assumption

end Market

structure Request (M : Arena Op) (d : Type) [Fintype d] where
  f : M.A
  aug : M.aug f = 0
  h : ℝ
  P : Page d
  n : ℕ
  R : Fin n → Cell d
  cover : Cover R

namespace Request

variable (q : Request M d)
def need : Tap M d := (q.f,base q.h)

variable (x : Fin q.n → M.Row)
def booth : Book M d :=
  run (Item.tag q.P) (M.X ∘ x) (net q.R q.h)
def diff := lc (M.X ∘ x) 1 - q.f

def gift : Tape M d :=
  ↑(q.booth x) ∪ Set.range (fun a : ℝ => (q.diff x, base a))

lemma row (j : Fin q.n) : (M.X (x j),base q.h) ∈ q.booth x :=
  in_net_run (j := j) base_pack

lemma facets (j : Fin q.n) (C) (h : C ∈ q.R j) :
    (M.X (x j),facet q.P C) ∈ q.gift x :=
  Or.inl (in_net_run (j := j) (facet_pack h))

lemma high (a : ℝ) : (q.diff x,base a) ∈ q.gift x := Or.inr ⟨_,rfl⟩

lemma diff_pos : M.aug (q.diff x) = 0 := by simp [diff,lc,q.aug]

end Request

namespace Market

variable {D : Market Op d} {S O : Book M d}

lemma cost_face {U} {e : M.Axis} (h : Face e S U) : D.Cost U S 0 :=
  cost_zero (Eventually.of_forall fun _ _ => Setup.cap_face h)

theorem Gap.split {g : ℝ} (hg : D.Gap S O g) (q : Request M d)
    {x : Fin q.n → M.Row} (hw : q.need ∈ S)
    (hi : Function.Injective x) (hx : ∀ j, Fresh (x j) S)
    (ho : ∀ j, Fresh (x j) O) (a : ℝ) :
    D.Gap (S ∪ insert (q.diff x,base a) (q.booth x)) O g := by
  let L : Form := ⟨0,a⟩
  let W := net q.R q.h
  let V := insert (1, Item.mark L) W
  let T := S ∪ q.booth x
  let z := due D.a W 1 L
  have hc : D.Cost T (insert (q.diff x,base a) T) z := by
    have hd : D.Local T (q.diff x) (base q.h) := by
      rw [Request.diff,lc_one]
      refine Local.sub ?_ (local_tap (Finset.mem_union_left _ hw))
      exact Finset.sum_induction _ (fun f => D.Local T f (base q.h))
        (fun _ _ => Local.add) local_zero fun j _ =>
          local_tap (Finset.mem_union_right _ (q.row x j))
    unfold z W
    rw [Peak.due_net D.pos q.cover]
    exact cost_put (P := q.P) (q.diff_pos x) hd hd (by simp) L
  have hu (j) := (hx j).union (ho j)
  have hf : Face (M.axis x 1)
      ((S ∪ O) ∪ run (Item.tag q.P) (M.X ∘ x) V)
      (insert (q.diff x,base a) T ∪ O) := by
    unfold T V
    rw [run_insert,Finset.insert_union, Finset.union_right_comm S (q.booth x)]
    rw [← Finset.union_insert]
    apply (face_fixed hu 1).union
    rw [Finset.insert_eq,Finset.insert_eq]
    have hs (j) : M.Face (M.axis x 1) ((M.X ∘ x) j) ((M.X ∘ x) j) 1 := M.face_X x 1 hi j
    refine Face.union ?_ (face_run hs)
    intro f t ht
    simp only [Finset.mem_singleton,Prod.mk.injEq] at ht
    obtain ⟨rfl,rfl⟩ := ht
    refine ⟨q.diff x,1,Finset.mem_singleton_self _,?_⟩
    rw [Request.diff,sub_eq_add_neg]
    have h0 : M.Face (M.axis x 1) 0 (-q.f) 1 :=
      (M.face_fixed x 1 (fun j => (hx j _ hw).neg)).hide zero_lt_one
    simpa using (face_lc hs 1).add h0
  rw [Finset.union_insert]
  intro r hr
  have hh := hg _ (((hc.trans hr).trans (cost_face hf)).cancel_sub
    (D.new_shift q.P W hi hx) (D.new_shift q.P V hi hu)
    (bill_limit D.B D.pos base_net L))
  simpa [z,W] using hh

end Market

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
