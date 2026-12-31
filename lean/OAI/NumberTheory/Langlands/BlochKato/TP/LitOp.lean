module
public import OAI.NumberTheory.Langlands.BlochKato.TP.LocalLit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Lit actions and operator intertwining
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric

variable {F e} {G H : Fabric R D} {r q : D}

namespace Studio.Fabric.Op

variable {M : Set D} (f : F.Op G K r)

/-- Two restrictions, same input representative. -/
theorem fork_rf (i : G.Covers K L) (j : G.Covers K M)
    (k : G.To L d M d) (h : c + r ≤ d)
    (x : (F.w c).space) :
    k.map.f (((f.restrict i).map h).f ((F.rf L c).f x)) =
      ((f.restrict j).map h).f ((F.rf M c).f x) := by
  rw [restrict_rf_apply,restrict_rf_apply]
  exact (i.to d).map_trans k _

theorem fork (i : G.Covers K L) (j : G.Covers K M)
    (k : G.To L d M d) (h : c + r ≤ d)
    {P : Set D} (u : F.To P c L c) (v : F.To P c M c)
    (x : F.slot P c) :
    k.map.f (((f.restrict i).map h).f (u.map.f x)) =
      ((f.restrict j).map h).f (v.map.f x) := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  exact f.fork_rf i j k h x

theorem square (i : G.Covers K L) (j : G.Covers K M)
    (u : F.To L c M c) (v : G.To L d M d) (h : c + r ≤ d)
    (x : F.slot L c) :
    v.map.f (((f.restrict i).map h).f x) =
      ((f.restrict j).map h).f (u.map.f x) := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  exact f.fork_rf i j v h x

end Studio.Fabric.Op

namespace Local.Lit

variable (l : Lit p F e) (m : Lit p G e) (n : Lit p H e)

/-- Equivariance with a given operator and all of its restrictions. -/
def Inter (f : F.Op G K r) : Prop :=
  ∀ ⦃L⦄ (i : G.Covers K L) {c d} (src : F.Seen e L c) (tgt : G.Seen e L d)
    (h : c + r ≤ d) (z : Light p) (x : F.slot L c),
    ((f.restrict i).map h).f ((l.act src z).f x) =
      (m.act tgt z).f (((f.restrict i).map h).f x)

variable {l m n} {f : F.Op G K r}

/-- It suffices to test after inserting a window. -/
theorem inter_test
    (test : ∀ {t : ℝ}, 0 ≤ t → ∀
      (i : G.Covers K (insert (e t) K))
      {c d : D} (src : F.Seen e (insert (e t) K) c) (tgt : G.Seen e (insert (e t) K) d)
      (h : c + r ≤ d) (z : Light p) (x),
      ((f.restrict i).map h).f ((l.act src z).f x) =
        (m.act tgt z).f (((f.restrict i).map h).f x)) :
    l.Inter m f := by
  intro L j c d src tgt h z x
  obtain ⟨s,hs,w⟩ := (F.seen_iff e).mp src
  obtain ⟨t,ht,y⟩ := _root_.id tgt
  let u := max s t
  have hu : 0 ≤ u := le_max_of_le_left hs
  let P := insert (e u) K
  have I : G.Covers K P := G.covers_subset (Set.subset_insert ..)
  have k : G.To P d L d := by
    refine ⟨le_rfl, ?_⟩
    rw [G.den_insert (map_nonneg e hu)]
    exact sup_le ((G.mono (sub_le_sub_left (e.monotone' (le_max_right ..)) _)).trans y) (j d)
  have a : F.To {e u} c P c := F.to_res (by simp [P]) c
  have b : F.To {e u} c L c := (F.winShortTo e c hs (le_max_left s t)).trans w
  obtain ⟨x,rfl⟩ := b.same_surj x
  have v := F.seen_win (d:=c) e hu
  have src' : F.Seen e P c := F.seen_insert e hu
  have tgt' : G.Seen e P d := G.seen_insert e hu
  rw [← l.natural v src le_rfl b, ← f.fork I j k h a b, ← f.fork I j k h a b,
    l.natural v src' le_rfl a, test hu I src' tgt', m.natural tgt' tgt le_rfl k]

namespace Inter

theorem map (hf : l.Inter m f) (src : F.Seen e K c) (tgt : G.Seen e K d)
    (h : c + r ≤ d) (z : Light p) (x : F.slot K c) :
    (f.map h).f ((l.act src z).f x) = (m.act tgt z).f ((f.map h).f x) := by
  simpa only [Op.restrict_refl] using hf (Covers.refl G K) src tgt h z x

theorem restrict (hf : l.Inter m f) (i : G.Covers K L) :
    l.Inter m (f.restrict i) := by
  intro _ j _ _ src tgt h z x
  rw [Op.restrict_restrict]
  apply hf

theorem cut (hf : l.Inter m f) (i : K ⊆ L) : l.Inter m (f.cut i) :=
  hf.restrict _

theorem pay (hf : l.Inter m f) (hr : r ≤ q) : l.Inter m (f.pay hr) := by
  intro _ j _ _ src tgt h z x
  rw [Op.restrict_pay,Op.pay_map]
  apply hf

theorem comp {g : G.Op H K q} (hg : m.Inter n g) (hf : l.Inter m f) :
    l.Inter n (g.comp f) := by
  apply inter_test
  intro t ht i c d src tgt h z x
  have j := G.covers_subset (Set.subset_insert (e t) K)
  have mid := G.seen_insert (d:=c+r) (K:=K) e ht
  rw [Op.restrict_comp _ _ _ j, Op.comp_map']
  rw [Hom.comp_f, LinearMap.comp_apply,hf j src mid,hg i mid tgt]
  rfl

theorem id (l : Lit p F e) (K) : l.Inter l (Op.id F K) := by
  intro _ i _ _ src tgt h z x
  rw [Op.restrict_id,Op.id_map]
  apply l.up

theorem zero : l.Inter m (0 : F.Op G K r) := by
  intro _ i _ _ src tgt h z x
  simp

theorem add {g : F.Op G K r} (hf : l.Inter m f) (hg : l.Inter m g) :
    l.Inter m (f + g) := by
  intro _ i _ _ src tgt h z x
  simp [hf i src tgt,hg i src tgt]

theorem neg (hf : l.Inter m f) : l.Inter m (-f) := by
  intro _ i _ _ src tgt h z x
  simp [hf i src tgt]

theorem mul {f g : F.Op F K 0} (hf : l.Inter l f) (hg : l.Inter l g) :
    l.Inter l (f*g) :=
  (hf.comp hg).pay _

theorem sum {ι : Type*} {v : Finset ι} {xs : ι → F.Op G K r}
    (h : ∀ i ∈ v, l.Inter m (xs i)) : l.Inter m (∑ i ∈ v, xs i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem diag {f : F.Op G K 0} (hf : l.Inter m f)
    (src : F.Seen e K d) (tgt : G.Seen e K d) (z : Light p) (x : F.slot K d) :
    (f.diag d).f ((l.act src z).f x) = (m.act tgt z).f ((f.diag d).f x) :=
  hf.map src tgt _ z x

theorem comm {f : F.Op F K 0} (hf : l.Inter l f)
    (src : F.Seen e K d) (z : Light p) :
    Commute (f.diag d) (l.act src z) :=
  Hom.ext_apply (hf.diag src src z)

end Inter

/-- Test an endomorphism by diagonal intertwining. -/
theorem diag_test {f : F.Op G K 0}
    (test : ∀ {t : ℝ}, 0 ≤ t → ∀ (i : G.Covers K (insert (e t) K))
      (d : D) (src : F.Seen e (insert (e t) K) d) (tgt : G.Seen e (insert (e t) K) d)
      (z : Light p) (x),
      ((f.restrict i).diag d).f ((l.act src z).f x) =
        (m.act tgt z).f (((f.restrict i).diag d).f x)) :
    l.Inter m f := by
  apply inter_test
  intro t ht i c d src tgt h z x
  have le : c ≤ d := by simpa using h
  have mid := G.seen_insert (d:=c) (K:=K) e ht
  rw [← Op.post_apply _ (add_zero c).le le, ← Op.post_apply _ (add_zero c).le le]
  rw [← Op.diag,test ht i _ src mid,m.up mid tgt]

end Local.Lit

namespace Studio.Fabric

def AllSeen (F : Fabric R D) (e : ℝ →+o D) (K : Set D) : Prop := ∀ d, F.Seen e K d

omit [IsOrderedAddMonoid D] in
theorem AllSeen.through (h : F.AllSeen e K) (i : F.Covers K L) : F.AllSeen e L :=
  fun d => (h d).imp fun _ ⟨ht,h⟩ => ⟨ht,h.trans (i d)⟩

def Op.ofDiag (g : ∀ d, F.slot K d ⟶d G.slot K d)
    (h : ∀ {c d} (le : c ≤ d) x, (G.up K le).f ((g c).f x) = (g d).f ((F.up K le).f x)) :
    F.Op G K 0 where
  map {c d} k := (G.up K (by simpa using k)).comp (g c)
  pre h' k := by
    ext x
    simp only [Hom.comp_f,LinearMap.comp_apply, ← h h', G.up_up]
  post k h := by
    ext x
    simp only [Hom.comp_f,LinearMap.comp_apply,G.up_up]

@[simp] theorem Op.ofDiag_diag (g : ∀ d, F.slot K d ⟶d G.slot K d) (h) (d) :
    (ofDiag g h).diag d = g d := by
  ext x
  exact G.up_self _ _ _

end Studio.Fabric

namespace Local.Lit

variable (l : Lit p F e)

def operator (src : F.AllSeen e K) : Light p →+* F.Op F K 0 where
  toFun z := Op.ofDiag (fun d => l.act (src d) z)
    (fun {c d} le => l.up (src c) (src d) le z)
  map_one' := Op.ext_diag fun d => by simp
  map_mul' _ _ := Op.ext_diag fun d => by simp
  map_zero' := Op.ext_diag fun d => by simp
  map_add' _ _ := Op.ext_diag fun d => by simp

@[simp] theorem operator_diag (src : F.AllSeen e K) (z) (d) :
    (l.operator src z).diag d = l.act (src d) z :=
  Op.ofDiag_diag _ (fun {c d} le => l.up (src c) (src d) le z) d

theorem operator_restrict (src : F.AllSeen e K) (z) (i : F.Covers K L) :
    (l.operator src z).restrict i = l.operator (src.through i) z := by
  apply Op.ext_diag
  intro d
  ext x
  obtain ⟨x,rfl⟩ := i.surj d x
  rw [Op.diag, Op.restrict_map_apply, ← Op.diag, operator_diag, operator_diag]
  exact l.natural _ _ le_rfl (i.to d) z x

variable {l} {e' : ℝ →+o D} {l' : Lit p F e'}

theorem Comm.inter (h : l.Comm l') (src : F.AllSeen e K) (z) :
    l'.Inter l' (l.operator src z) := by
  apply diag_test
  intro t ht i d s _ y x
  rw [operator_restrict,operator_diag]
  exact congrArg (fun f : End (F.slot _ d) => f.f x) (h _ s z y)

theorem Inter.operator_comm {f : F.Op F K 0} (hf : l.Inter l f)
    (src : F.AllSeen e K) (z) : Commute f (l.operator src z) := by
  refine Op.ext_diag fun d => ?_
  rw [Op.mul_diag,Op.mul_diag,operator_diag]
  exact hf.comm _ _

theorem Comm.operators (h : l.Comm l') (src : F.AllSeen e K) (src' : F.AllSeen e' K) (z z') :
    Commute (l.operator src z) (l'.operator src' z') :=
  (h.inter src z).operator_comm src' z'

theorem Inter.move {m : Lit p G e} {f : F.Op G K r} (hf : l.Inter m f)
    (src : F.AllSeen e K) (tgt : G.AllSeen e K) (z) :
    (f.comp (l.operator src z)).pay (zero_add r).le =
      ((m.operator tgt z).comp f).pay (add_zero r).le := by
  refine Op.ext (fun c d h => ?_)
  rw [Op.pay_map,Op.pay_map,f.comp_map _ (add_zero c).le h,
    Op.comp_map _ f h (add_zero d).le, ← Op.diag, ← Op.diag,operator_diag,operator_diag]
  exact Hom.ext_apply (hf.map (src c) (tgt d) h z)
