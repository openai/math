module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Play

/-!
# Paying pins

Additive inclusion with cokernel killed by a power of the depth parameter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


variable {L V W : Type} [CommRing L] [AddCommGroup V] [AddCommGroup W]

/-- A pair of commuting actions, as on an edge cap. -/
structure Mesh (L V : Type) [CommRing L] [AddCommGroup V] where
  x : Act L V
  y : Act L V
  commute (r s : L) (v) : x r (y s v) = y s (x r v)

def Sync (a : Act L V) (b : Act L W) (f : V →+ W) : Prop :=
  ∀ r v, f (a r v) = b r (f v)

structure Pay (z : L) (a : Act L V) (b : Act L W) (f : V →+ W) : Prop where
  sync : Sync a b f
  inj : Function.Injective f
  deep : ∃ n : ℕ, ran (b (z^n)) ≤ ran f

variable {a : Act L V} {b : Act L W} {f : V →+ W} {z x : L} {ι : Type}

lemma Sync.send (h : Sync a b f) {v} (m : v ∈ ran (a x)) : f v ∈ ran (b x) := by
  obtain ⟨_,rfl⟩ := m; rw [h]; exact mem_ran _ _

lemma Pay.reflect (h : Pay z a b f) (cop : IsCoprime x z) {v}
    (m : f v ∈ ran (b x)) : v ∈ ran (a x) := by
  obtain ⟨w,e⟩ := m
  obtain ⟨n,d⟩ := h.deep
  obtain ⟨u,r⟩ := d (mem_ran _ w)
  exact ran_cancel a (cop.pow_right (n := n)) ⟨u,h.inj (by
    rw [h.sync,h.sync,r,act_comm,e])⟩

lemma approximate (deep : ∃ n : ℕ, ran (b (z^n)) ≤ ran f)
    (cop : IsCoprime x z) (w : W) : ∃ v, w - f v ∈ ran (b x) := by
  obtain ⟨n,d⟩ := deep
  obtain ⟨r,s,e⟩ := cop.pow_right (n := n)
  obtain ⟨v,g⟩ := d (mem_ran _ (b s w))
  have : b x (b r w) + f v = w := by
    rw [g,act_comm b x r,act_comm b (z^n) s,← act_mul,← act_mul,← act_add,e,act_one]
    rfl
  exact ⟨v,b r w,eq_sub_of_add_eq this⟩

lemma approximate_col (deep : ∃ n : ℕ, ran (b (z^n)) ≤ ran f)
    (cop : IsCoprime x z) (w : ι → W) :
    ∃ v, w - col f v ∈ ran (col (b x)) := by
  choose v m using fun i => approximate deep cop (w i)
  exact ⟨v,col_range.mpr m⟩

namespace Mesh

variable (m : Mesh L V)

/-- Range sum for x-leg and y-leg operators. -/
abbrev pair (r s : L) := ran (m.x r) ⊔ ran (m.y s)

lemma pair_act {r s v} (t) (h : v ∈ m.pair r s) : m.x t v ∈ m.pair r s := by
  obtain ⟨_,_,rfl⟩ := ran_pair.mp h
  rw [map_add,m.commute,act_comm]
  exact AddSubgroup.add_mem_sup (mem_ran _ _) (mem_ran _ _)

lemma pair_cancel {r s t v} (cop : IsCoprime r t) (h : m.x t v ∈ m.pair r s) :
    v ∈ m.pair r s :=
  reflect_act m.x cop le_sup_left (fun c _ => m.pair_act c) h

lemma pair_mono {r s r' s' : L} (hr : r' ∣ r) (hs : s' ∣ s) :
    m.pair r s ≤ m.pair r' s' :=
  sup_le_sup (ran_le m.x hr) (ran_le m.y hs)

lemma pair_left {r s v} (h : v ∈ ran (m.x r)) : v ∈ m.pair r s :=
  AddSubgroup.mem_sup_left h

lemma pair_right {r s v} (h : v ∈ ran (m.y s)) : v ∈ m.pair r s :=
  AddSubgroup.mem_sup_right h

variable {m} {k : Mesh L W}

lemma pair_reflect (p : Pay z m.x k.x f) (y : Sync m.y k.y f)
    {r s} (cop : IsCoprime r z) {v}
    (h : f v ∈ k.pair r s) : v ∈ m.pair r s := by
  obtain ⟨a,b,e⟩ := ran_pair.mp h
  obtain ⟨n,d⟩ := p.deep
  obtain ⟨a',ea⟩ := d (mem_ran _ a)
  obtain ⟨b',eb⟩ := d (mem_ran _ b)
  apply m.pair_cancel (cop.pow_right (n := n))
  refine ran_pair.mpr ⟨a',b',p.inj ?_⟩
  rw [map_add,p.sync,p.sync,y,ea,eb,← e,map_add,k.commute,act_comm]

end Mesh

def Act.stack (a : Act L V) (ι : Type) : Act L (ι → V) :=
  ⟨(cols ι).comp a.action⟩

lemma stack_apply (a : Act L V) (x) : a.stack ι x = col (a x) := rfl

lemma col_mul (a : Act L V) (r s) (v : ι → V) :
    col (a (r*s)) v = col (a r) (col (a s) v) :=
  act_mul (a.stack ι) r s v

lemma col_cancel (a : Act L V) {r s} (cop : IsCoprime r s) {v : ι → V}
    (h : col (a s) v ∈ ran (col (a r))) : v ∈ ran (col (a r)) :=
  ran_cancel (a.stack ι) cop h

def Mesh.stack (m : Mesh L V) (ι : Type) : Mesh L (ι → V) where
  x := m.x.stack ι
  y := m.y.stack ι
  commute r s v := funext fun i => m.commute r s (v i)

lemma Mesh.mv_pair [Fintype ι] (m : Mesh L V) (M : Matrix ι ι L)
    {r s} {v : ι → V} (h : ∀ i, v i ∈ m.pair r s) (i) :
    mv m.x M v i ∈ m.pair r s :=
  sum_mem fun j _ => m.pair_act _ (h j)

lemma Sync.col_act (h : Sync a b f) (r) (v : ι → V) :
    col f (col (a r) v) = col (b r) (col f v) :=
  funext fun i => h r (v i)

lemma col_inj (h : Function.Injective f) :
    Function.Injective (col (i := ι) f) :=
  fun _ _ e => funext fun i => h (congrFun e i)

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
