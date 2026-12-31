module

public import OAI.Geometry.PlaneColoring.Band.Tree.LocalChecks

/-!
# From local checks to global tree invariants
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band

open Book Pipes
namespace Tree.Cert

abbrev lo (d : Tree) (i : Ctx) : ℕ := (d.get i).tin.toNat
abbrev hi (d : Tree) (i : Ctx) : ℕ := (d.get i).last.toNat
def Branch (d : Tree) (i : Ctx) : Prop := d.valid i ∧ ¬d.leaf i

variable {d : Tree} {i j k : Ctx} {b : Bool} {e : Epoch}

lemma anc_iff : d.anc i j ↔
    (d.valid i ∧ d.valid j) ∧ lo d i ≤ lo d j ∧ lo d j ≤ hi d i := by
  simp [anc, BitVec.ult_eq_decide, and_assoc]

lemma leaf_iff : d.leaf i ↔ lo d i = hi d i := by
  simp [leaf, lo, hi, BitVec.toNat_inj]

lemma front_iff : d.front e i ↔
    d.valid i ∧ (d.birth i).toNat ≤ e.toNat ∧
      (d.leaf i ∨ e.toNat < (d.get i).split.toNat) := by
  simp [front, BitVec.ult_eq_decide, and_assoc]

variable (c : Cert d)
include c

lemma edge (h : Branch d i) (b) : Checks.onEdge d i b := by
  have := (c.children i h.1 h.2).1
  cases b; exact this.1; exact this.2

lemma cvalid (h : Branch d i) (b) : d.valid (d.child i b) := (c.edge h b).1.1

lemma cid (h : Branch d i) (b) : i.toNat < (d.child i b).toNat := (c.edge h b).1.2.1

lemma parent (h : Branch d i) (b) : (d.get (d.child i b)).parent = i :=
  (c.edge h b).1.2.2

lemma cty (h : Branch d i) (b) : d.ty i = d.ty (d.child i b) :=
  (c.edge h b).2.1.1

lemma cbirth (h : Branch d i) (b) : d.birth (d.child i b) = (d.get i).split :=
  (c.edge h b).2.1.2

lemma active (h : Branch d i) (b) : (d.get (d.child i b)).active = b :=
  (c.edge h b).2.2.1

lemma split (h : Branch d i) :
    lo d (d.child i false) = lo d i + 1 ∧
    lo d (d.child i true) = hi d (d.child i false) + 1 ∧
    hi d (d.child i true) = hi d i := by
  obtain ⟨h1, h2, h3⟩ := (c.children i h.1 h.2).2.1
  exact ⟨h1, h2, congrArg BitVec.toNat h3⟩

lemma width (h : d.valid i) : lo d i ≤ hi d i :=
  (c.node i h).1.1

lemma inv (h : d.valid i) : c.hints.inv.row (lo d i) = i :=
  (c.node i h).1.2

lemma bounds (h : Branch d i) (b) :
    lo d i < lo d (d.child i b) ∧ hi d (d.child i b) ≤ hi d i := by
  have := c.split h
  have := c.width (c.cvalid h false)
  have := c.width (c.cvalid h true)
  cases b <;> omega

lemma ancRefl (h : d.valid i) : d.anc i i :=
  anc_iff.mpr ⟨⟨h,h⟩, le_rfl, c.width h⟩

lemma ancChild (h : Branch d i) (b) : d.anc i (d.child i b) :=
  anc_iff.mpr ⟨⟨h.1, c.cvalid h b⟩, (c.bounds h b).1.le,
    (c.width (c.cvalid h b)).trans (c.bounds h b).2⟩

lemma rootAnc (h : d.valid i) : d.anc (d.root (d.ty i)) i :=
  (c.node i h).2.1.2

/-- Ancestry corresponds to actual descent. -/
lemma down (h : d.anc i j) (hne : i ≠ j) :
    Branch d i ∧ ∃ b, d.anc (d.child i b) j := by
  obtain ⟨⟨hi,hj⟩,h1,h2⟩ := anc_iff.mp h
  have hne' : lo d i ≠ lo d j := by
    intro eq
    apply hne
    calc
      i = c.hints.inv.row (lo d i) := (c.inv hi).symm
      _ = c.hints.inv.row (lo d j) := by rw [eq]
      _ = j := c.inv hj
  have hb : Branch d i := ⟨hi, fun h => by have := leaf_iff.mp h; omega⟩
  refine ⟨hb, ?_⟩
  have := c.split hb
  by_cases hleft : lo d j ≤ Cert.hi d (d.child i false)
  · exact ⟨false, anc_iff.mpr ⟨⟨c.cvalid hb _, hj⟩, by omega⟩⟩
  · exact ⟨true, anc_iff.mpr ⟨⟨c.cvalid hb _, hj⟩, by omega⟩⟩

lemma descend (A : Ctx → Prop) (h : d.anc i j) (start : A i)
    (step : ∀ k b, Branch d k → A k → A (d.child k b)) : A j := by
  induction n : lo d j - lo d i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hc : i = j
    · exact hc ▸ start
    obtain ⟨hb,b,hb'⟩ := c.down h hc
    have := (c.bounds hb b).1
    have := (anc_iff.mp hb').2.1
    exact ih _ (by omega) hb' (step i b hb start) rfl

lemma nested (h : d.anc i j) : hi d j ≤ hi d i :=
  c.descend (fun k => hi d k ≤ hi d i) h le_rfl
    fun _ _ hb ih => (c.bounds hb _).2.trans ih

lemma ancTrans (h : d.anc i j) (h' : d.anc j k) : d.anc i k := by
  obtain ⟨⟨h1,_⟩,h2,_⟩ := anc_iff.mp h
  obtain ⟨⟨_,h3⟩,h4,h5⟩ := anc_iff.mp h'
  exact anc_iff.mpr ⟨⟨h1,h3⟩, h2.trans h4, h5.trans (c.nested h)⟩

lemma ancTy (h : d.anc i j) : d.ty i = d.ty j :=
  c.descend (fun k => d.ty i = d.ty k) h rfl
    fun _ _ hb ih => ih.trans (c.cty hb _)

lemma ancLe (h : d.anc i j) : i.toNat ≤ j.toNat :=
  c.descend (fun k => i.toNat ≤ k.toNat) h le_rfl
    fun _ _ hb ih => ih.trans (c.cid hb _).le

lemma up (h : d.anc i j) (hne : i ≠ j) :
    ∃ k b, d.anc i k ∧ Branch d k ∧ d.child k b = j := by
  refine (c.descend (fun x => d.anc i x ∧ (i ≠ x →
    ∃ k b, d.anc i k ∧ Branch d k ∧ d.child k b = x)) h ?_ ?_).2 hne
  · exact ⟨c.ancRefl (anc_iff.mp h).1.1, fun hn => (hn rfl).elim⟩
  · exact fun _ _ hb ih =>
      ⟨c.ancTrans ih.1 (c.ancChild hb _), fun _ => ⟨_, _, ih.1, hb, rfl⟩⟩

lemma cases (h : d.valid i) :
    (∃ t, i = d.root t) ∨ ∃ k b, Branch d k ∧ i = d.child k b := by
  by_cases he : d.root (d.ty i) = i
  · exact .inl ⟨_, he.symm⟩
  obtain ⟨_, _, _, hb, he⟩ := c.up (c.rootAnc h) he
  exact .inr ⟨_, _, hb, he.symm⟩

/-! Epochs and frontiers. -/

lemma ancBirth (h : d.anc i j) :
    (d.birth i).toNat ≤ (d.birth j).toNat :=
  c.descend (fun k => (d.birth i).toNat ≤ (d.birth k).toNat) h le_rfl
    fun _ _ hb ih => ih.trans (by rw [c.cbirth hb]; exact (c.node _ hb.1).2.1.1)

lemma frontAnc (vk : d.valid k) (hk : d.leaf k) (e) :
    ∃ i, d.front e i ∧ d.anc i k := by
  by_cases hb : (d.birth k).toNat ≤ e.toNat
  · exact ⟨_, front_iff.mpr ⟨vk,hb,.inl hk⟩, c.ancRefl vk⟩
  refine c.descend
    (fun j => ¬(d.birth j).toNat ≤ e.toNat → ∃ i, d.front e i ∧ d.anc i j)
    (c.rootAnc vk) ?_ ?_ hb
  · intro hn
    exact (hn (by rw [(c.root _).2.2.1]; exact Nat.zero_le _)).elim
  · intro i b h ih hn
    by_cases hb' : (d.birth i).toNat ≤ e.toNat
    · rw [c.cbirth h] at hn
      exact ⟨_, front_iff.mpr ⟨h.1,hb',.inr (lt_of_not_ge hn)⟩, c.ancChild h b⟩
    · obtain ⟨_, hf, ha⟩ := ih hb'
      exact ⟨_, hf, c.ancTrans ha (c.ancChild h b)⟩

lemma frontMono (hi : d.anc i k) (hj : d.anc j k)
    (hf : d.front e j) (he : d.birth i ≤ e) : d.anc i j := by
  obtain ⟨⟨vi,_⟩,li,ri⟩ := anc_iff.mp hi
  obtain ⟨⟨vj,_⟩,lj,rj⟩ := anc_iff.mp hj
  by_cases h : lo d i ≤ lo d j
  · exact anc_iff.mpr ⟨⟨vi,vj⟩, h, lj.trans ri⟩
  have hji := (lt_of_not_ge h).le
  have ne : j ≠ i := by rintro rfl; exact h le_rfl
  obtain ⟨hb,b,ha⟩ := c.down (anc_iff.mpr ⟨⟨vj,vi⟩, hji, li.trans rj⟩) ne
  have := (c.ancBirth ha).trans he
  rw [c.cbirth hb] at this
  exact (((front_iff.mp hf).2.2.resolve_left hb.2).not_ge this).elim

/-! Groups and mask preservation. -/

omit c in
private lemma bound {r s : ℕ} {x : BitVec r} {y z : BitVec s} {m : BitVec (r+s)}
    (hle : y.toNat ≤ z.toNat) (h : (x ++ z) < m) : (x ++ y) < m := by
  rw [BitVec.lt_def, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt]
  rw [BitVec.lt_def, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt z.isLt] at h
  omega

lemma kBound (h : d.valid i) (g : GI) :
    ((d.get i).grp ++ g) < c.hints.kSize :=
  bound (by exact Nat.le_of_lt_succ g.isLt) (c.node i h).2.2.1.2.1

lemma mBound (h : d.valid i) (p : Q) :
    ((d.get i).mask ++ p.idx) < c.hints.mSize :=
  bound (by exact Nat.le_of_lt_succ p.idx.isLt) (c.node i h).2.2.1.2.2

lemma closure (h : d.valid i) {g f} (hg : d.K i g) (hf : d.K i f) :
    d.K i (g.comp f) ∧ d.K i g.inv :=
  c.closureK _ _ _ (c.kBound h g) hg (c.kBound h f) hf

lemma stab (h : d.valid i) {g} (hg : d.K i g) :
    g.stab (d.ty i) ∧ d.K (d.get i).parent g :=
  c.upK _ _ h (c.kBound h g) hg

lemma ancK (h : d.anc i j) {g} : d.K j g → d.K i g := by
  refine c.descend (fun k => d.K k g → d.K i g) h id ?_
  intro k b hb ih hg
  have := (c.stab (c.cvalid hb b) hg).2
  rw [c.parent hb] at this
  exact ih this

lemma hitK (h : d.valid i) (ha : (d.get i).active)
    {g p} (hg : d.K i g) (hp : d.hit i p) (ht : p.ty = d.ty i) :
    d.hit i (g.q p) := by
  obtain ⟨hr, h1,h2,h3⟩ := (c.node i h).2.2.2 ha
  unfold hit at hp ⊢
  unfold K at hg
  rw [h3] at hp ⊢
  rw [h2] at hg
  exact c.masks _ g p hr (c.kBound hr.1 _) hg (c.mBound hr.1 _) hp (ht.trans h1)

theorem good : d.Good where
  anc_valid h := (anc_iff.mp h).1.1
  anc_refl := c.ancRefl
  anc_trans := c.ancTrans
  anc_ty := c.ancTy
  anc_K h := c.ancK h
  K_stab h hg := (c.stab h hg).1
  K_zero h := (c.node _ h).2.2.1.1
  K_comp h hg hf := (c.closure h hg hf).1
  K_inv h hg := (c.closure h hg hg).2
  root_K := c.rootK _ _
  root_anc := c.rootAnc
  child_anc h hk hi := (c.down h (by rintro rfl; exact hi hk)).2
  front_anc := c.frontAnc
  front_mono := c.frontMono

/-! Prior positive marks. -/

omit c in
lemma mark_iff : d.mark i j ↔ (d.get j).active ∧ d.anc j i := by
  simp [mark]

variable {m : Mark}

lemma mark_up (hm : d.mark i m) (hne : m ≠ i) :
    d.valid (d.get i).parent ∧ (d.get i).parent.toNat < i.toNat ∧
    d.mark (d.get i).parent m := by
  obtain ⟨ha,h⟩ := mark_iff.mp hm
  obtain ⟨_, _, hu, hb, rfl⟩ := c.up h hne
  rw [c.parent hb]
  exact ⟨hb.1, c.cid hb _, mark_iff.mpr ⟨ha,hu⟩⟩

lemma root_props (t) :
    (d.get (d.root t)).parent = d.root t ∧
    (d.get (d.root t)).keep = d.root t ∧
    ¬(d.get (d.root t)).active :=
  (c.root t).2.2.2

lemma mark_root (t) : ¬d.mark (d.root t) m := by
  intro hm
  by_cases he : m = d.root t
  · subst m
    exact (c.root_props t).2.2 (mark_iff.mp hm).1
  have := (c.mark_up hm he).2.1
  rw [(c.root_props t).1] at this
  exact lt_irrefl _ this

lemma mark_child (hb : Branch d i) (hm : d.mark (d.child i b) m) :
    d.mark i m ∨ (b ∧ m = d.child i b) := by
  by_cases he : m = d.child i b
  · subst m
    exact .inr ⟨(c.active hb b).symm.trans (mark_iff.mp hm).1, rfl⟩
  have := (c.mark_up hm he).2.2
  rw [c.parent hb] at this
  exact .inl this

def KeepOK (d : Tree) (i : Ctx) : Prop :=
  d.anc (d.get i).keep i ∧ ∀ m, d.mark i m → d.mark (d.get i).keep m

lemma keep (h : d.valid i) : KeepOK d i := by
  refine c.descend (KeepOK d) (c.rootAnc h) ?_ ?_
  · unfold KeepOK
    rw [(c.root_props _).2.1]
    exact ⟨c.ancRefl (c.root _).1, fun _ => id⟩
  intro i b hb ih
  unfold KeepOK
  rw [(c.edge hb b).2.2.2]
  split
  · exact ⟨c.ancRefl (c.cvalid hb _), fun _ => id⟩
  · rename_i hn
    refine ⟨c.ancTrans ih.1 (c.ancChild hb b), fun m hm => ih.2 m ?_⟩
    exact (c.mark_child hb hm).resolve_right (fun he => hn he.1)

lemma priorAnc (h : d.valid i) : d.anc (d.prior i) i := by
  unfold prior
  rcases c.cases h with ⟨t,rfl⟩ | ⟨_,b,hb,rfl⟩
  · rw [(c.root_props t).1]
    exact (c.keep h).1
  · rw [c.parent hb]
    exact c.ancTrans (c.keep hb.1).1 (c.ancChild hb b)

omit c in
lemma no_iff : d.no i ↔ ¬(d.get i).active ∧ (d.get i).parent ≠ i := by
  simp [no]

lemma priorLt (h : d.valid i) (hn : (d.get i).active ∨ d.no i) :
    (d.prior i).toNat < i.toNat := by
  rcases c.cases h with ⟨t,rfl⟩ | ⟨_,b,hb,rfl⟩
  · have := hn.resolve_left (c.root_props t).2.2
    exact ((no_iff.mp this).2 (c.root_props t).1).elim
  · unfold prior
    rw [c.parent hb]
    exact (c.ancLe (c.keep hb.1).1).trans_lt (c.cid hb b)

theorem priorOK : d.PriorOK where
  prior_anc := c.priorAnc
  prior_lt := c.priorLt
  earlier hm hne := by
    obtain ⟨h,hlt,hp⟩ := c.mark_up hm hne
    exact ⟨(c.keep h).2 _ hp, (c.ancLe (c.keep h).1).trans_lt hlt⟩

end Tree.Cert
end OAI.Geometry.PlaneColoring.Band
