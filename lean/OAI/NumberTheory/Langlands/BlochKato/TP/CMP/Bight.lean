module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Docks

/-!
# Depths local to subsets of places and root-place splitting
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]

/-- Characteristic pin for a subset of absolute places over `v`. -/
def Checkers (v : VPlace) (U : Set PinPoint) (p : Pin) :=
  ∀ x, p x = if x.rational = v ∧ x ∈ U then 1 else 0

lemma Checkers.nonneg {v U p} (h : Checkers v U p) : 0 ≤ p := by
  intro x; simp only [Voice.zero_apply,h x]; split <;> simp

namespace Port

variable {F : Fabric R (Paint K)} {k : Set (Paint K)} {s : Finset ℕ} {i : ℕ}
  {Z : DC R}
  (r : Port F k Z s i)

abbrev lot (p : Pin) := r.strand (-tack K i p)

lemma lot_anti : Antitone r.lot :=
  fun _ _ h => r.mono (Pegs.tack r.here _).neg (Pegs.tack r.here _).neg
    (neg_le_neg (tack_mono K i h))

/-- Depth on given place part. -/
def bight (v : VPlace) (U : Set PinPoint) (t : ℝ) : Submodule R Z where
  carrier := {z | ∃ p, z ∈ r.lot p ∧ ∀ x : PinPoint, x.rational = v → x ∈ U → t ≤ p x}
  add_mem' := by
    rintro x y ⟨p,h,m⟩ ⟨q,g,n⟩
    exact ⟨p ⊓ q, Submodule.add_mem _ (r.lot_anti inf_le_left h)
      (r.lot_anti inf_le_right g), fun z e u => le_min (m z e u) (n z e u)⟩
  smul_mem' := by
    rintro c z ⟨p,h,m⟩
    exact ⟨p,Submodule.smul_mem _ _ h,m⟩
  zero_mem' :=
    ⟨t • Pin.base v, Submodule.zero_mem _, fun x e _ => by simp [e]⟩

variable {v : VPlace} {t : ℝ} {U V : Set PinPoint}

lemma bight_anti : Antitone (r.bight v U) := by
  rintro _ _ l z ⟨p,h,m⟩
  exact ⟨p,h,fun x e u => l.trans (m x e u)⟩

lemma bight_subset (l : U ⊆ V) : r.bight v V t ≤ r.bight v U t := by
  rintro z ⟨p,h,m⟩; exact ⟨p,h,fun x e u => m x e (l u)⟩

lemma line_bight : r.raft.line v t ≤ r.bight v U t := by
  rintro z ⟨d,l,h⟩; exact ⟨jet d,h,fun x e _ => by simpa [e]⟩

lemma bight_univ : r.bight v Set.univ t ≤ r.raft.line v t := by
  rintro z ⟨p,h,m⟩
  obtain ⟨d,l⟩ := jet_cofinal (-p)
  refine ⟨alter (-d) v t, by simp, r.lot_anti (a:=jet (alter (-d) v t)) ?_ h⟩
  intro x; rw [jet_apply]
  by_cases e : x.rational = v
  · rw [e, alter_at]; exact m x e trivial
  · rw [alter_off _ _ e]; simpa using neg_le_neg (l x)

lemma bight_d {z} : z ∈ r.bight v U t → Z.d z ∈ r.bight v U t := by
  rintro ⟨p,⟨x,rfl⟩,m⟩; rw [DC.Hom.d_f]; exact ⟨p, ⟨_,rfl⟩,m⟩

lemma bight_part {z} : z ∈ r.bight v U t → Z.p 0 z ∈ r.bight v U t := by
  rintro ⟨p,⟨x,rfl⟩,m⟩; rw [DC.Hom.p_f]; exact ⟨p, ⟨_,rfl⟩,m⟩

variable {r}

namespace Tight

variable (k₀ : r.Tight)
include k₀

lemma lot_meet (p q) : r.lot p ⊓ r.lot q ≤ r.lot (p ⊔ q) := by
  simpa only [← neg_sup, zero_add, map_neg] using k₀.inf .zero (-p) (-q)

lemma lot_join (p q) : r.lot (p ⊓ q) ≤ r.lot p ⊔ r.lot q := by
  simpa only [← neg_inf, zero_add, map_neg] using k₀.sup .zero (-p) (-q)

lemma bight_union : r.bight v U t ⊓ r.bight v V t ≤ r.bight v (U ∪ V) t := by
  rintro z ⟨⟨p,h,m⟩,⟨q,g,n⟩⟩
  refine ⟨_,k₀.lot_meet _ _ ⟨h,g⟩, ?_⟩
  rintro x e (u|u)
  · exact (m x e u).trans (le_max_left ..)
  · exact (n x e u).trans (le_max_right ..)

lemma bight_compl :
    r.bight v U t ⊓ r.bight v Uᶜ t ≤ r.raft.line v t :=
  k₀.bight_union.trans (by rw [Set.union_compl_self]; exact r.bight_univ)

lemma bight_split (o : r.raft.OK) {p} (c : Checkers v U p) (z : Z) :
    z ∈ r.bight v U t ⊔ r.bight v Uᶜ t := by
  obtain ⟨d,h⟩ := o.cover z
  let a := jet d + (t - d v) • p
  let b := jet d + (t - d v) • (Pin.base v - p)
  have l : a ⊓ b ≤ jet d := by
    intro x
    by_cases m : x.rational = v ∧ x ∈ U
    · apply min_le_of_right_le
      simp [b,c x,m]
    · apply min_le_of_left_le
      simp [a,c x,m]
  obtain ⟨x,u,y,v',rfl⟩ := Submodule.mem_sup.mp (k₀.lot_join a b (r.lot_anti l h))
  exact Submodule.add_mem_sup
    ⟨a,u,fun w e f => by simp [a,c w,e,f]⟩
    ⟨b,v',fun w e f => by rw [Set.mem_compl_iff] at f; simp [b,c w,e,f]⟩

lemma cut_bight {p} (c : Checkers v U p) (d : Holes) (t : ℝ) (n : 0 ≤ t) x :
    (F.cut k (tack K i (t • p)) (-drip K i d)).f x = 0 ↔
      (r.emb _).f x ∈ r.bight v U (d v+t) := by
  let a := jet d + t • p
  rw [r.cut_zero (Pegs.drip r.here _).neg (Pegs.tack r.here _)
    ((tack_nonneg K i).mpr (smul_nonneg n c.nonneg)),
    show -drip K i d - tack K i (t • p) = -tack K i a from by
      unfold a; rw [map_add,neg_add,sub_eq_add_neg]; rfl]
  constructor
  · exact fun h => ⟨a,h,fun w e f => by simp [a,c w,e,f]⟩
  · rintro ⟨q,h,m⟩
    have l : a ≤ jet d ⊔ q := by
      intro w
      by_cases f : w.rational = v ∧ w ∈ U
      · exact le_max_of_le_right (by simpa [a,c w,f] using m w f.1 f.2)
      · exact le_max_of_le_left (by simp [a,c w,f])
    exact r.lot_anti l (k₀.lot_meet (jet d) q ⟨⟨x,rfl⟩,h⟩)

end Tight

variable {C : Curve R}
variable (r) (f : C.Fil) (σ : C.A →ₗ[R] Z)

/-- Depth condition local to U in Laurent sections. -/
def bay (v : VPlace) (U : Set PinPoint) (t : ℝ) : Submodule R (C.L v) where
  carrier := {y | ∃ x ∈ r.bight v U t, r.raft.Matches f σ v t x y}
  zero_mem' := ⟨0,Submodule.zero_mem _,Raft.matches_logs (Submodule.zero_mem _) (Submodule.zero_mem _)⟩
  add_mem' := by
    rintro _ _ ⟨_,h,m⟩ ⟨_,g,n⟩; exact ⟨_,Submodule.add_mem _ h g,m.add n⟩
  smul_mem' := by
    rintro c _ ⟨_,h,m⟩; exact ⟨_,Submodule.smul_mem _ _ h,m.smul c⟩

lemma bay_anti : Antitone (r.bay f σ v U) := by
  rintro _ _ l y ⟨_,h,m⟩; exact ⟨_,r.bight_anti l h,m.mono l⟩

lemma bay_subset (l : U ⊆ V) : r.bay f σ v V t ≤ r.bay f σ v U t := by
  rintro y ⟨_,h,m⟩; exact ⟨_,r.bight_subset l h,m⟩

lemma tail_bay : f.tail v t ≤ r.bay f σ v U t :=
  fun _ h => ⟨0,Submodule.zero_mem _,Raft.matches_logs (Submodule.zero_mem _) h⟩

def dark (v : VPlace) (U : Set PinPoint) : Submodule R (C.L v) :=
  ⨅ t, r.bay f σ v U t

lemma dark_subset (l : U ⊆ V) : r.dark f σ v V ≤ r.dark f σ v U :=
  iInf_mono fun _ => r.bay_subset f σ l

variable {r f σ} (o : r.raft.On f σ)
include o

lemma bay_iff {x y} (h : r.raft.Matches f σ v t x y) :
    y ∈ r.bay f σ v U t ↔ x ∈ r.bight v U t := by
  refine ⟨?_,fun m => ⟨_,m,h⟩⟩
  rintro ⟨w,m,n⟩
  have e := (o.mem_line_iff (h.sub n)).mpr (by simp)
  simpa using Submodule.add_mem _ (r.line_bight e) m

lemma bay_univ : r.bay f σ v Set.univ t ≤ f.tail v t := by
  rintro y ⟨_,m,h⟩; exact (o.mem_line_iff h).mp (r.bight_univ m)

lemma dark_univ : r.dark f σ v Set.univ ≤ ⊥ :=
  fun y h => (o.sep v y fun t => bay_univ o (iInf_le (r.bay f σ v Set.univ) t h))

variable (k₀ : r.Tight)
include k₀

lemma bay_union :
    r.bay f σ v U t ⊓ r.bay f σ v V t ≤ r.bay f σ v (U ∪ V) t := by
  rintro y ⟨⟨_,m,h⟩,p⟩
  exact ⟨_, k₀.bight_union ⟨m,(bay_iff o h).mp p⟩,h⟩

lemma bay_compl :
    r.bay f σ v U t ⊓ r.bay f σ v Uᶜ t ≤ f.tail v t :=
  (bay_union o k₀).trans (by rw [Set.union_compl_self]; exact bay_univ o)

lemma dark_union :
    r.dark f σ v U ⊓ r.dark f σ v V ≤ r.dark f σ v (U ∪ V) :=
  le_iInf fun _ => (inf_le_inf (iInf_le _ _) (iInf_le _ _)).trans (bay_union o k₀)

lemma bay_split {p} (c : Checkers v U p) (y : C.L v) (t : ℝ) :
    ∃ b ∈ r.bay f σ v U t, y-b ∈ r.bay f σ v Uᶜ t := by
  obtain ⟨x,hx,n,-⟩ := o.one_match v y (Finsupp.single v t)
  rw [Finsupp.single_eq_same] at n
  obtain ⟨a,h,b,g,rfl⟩ := Submodule.mem_sup.mp (k₀.bight_split (t:=t) o.toOK c x)
  have dx := o.d_mem n
  rw [map_add] at dx
  have da : Z.d a ∈ r.raft.line v t :=
    k₀.bight_compl (U:=U) ⟨r.bight_d h, by
      simpa using Submodule.sub_mem _ (r.line_bight dx) (r.bight_d g)⟩
  obtain ⟨z,l⟩ := o.has_match (v:=v) (t:=t) (x:=Z.p 0 a) (by simp)
    (by rw [Z.dp]; exact r.raft.p_line _ da)
  exact ⟨_,⟨_,r.bight_part h,l⟩,⟨_,by
      rw [← hx,map_add,add_sub_cancel_left]
      exact r.bight_part g, n.sub l⟩⟩

lemma dark_split {p} (c : Checkers v U p) (y : C.L v) :
    ∃ b ∈ r.dark f σ v U, y-b ∈ r.dark f σ v Uᶜ := by
  choose b h g using bay_split o k₀ c y
  have seq t s (l : t ≤ s) : b s - b t ∈ f.tail v t :=
    bay_compl o k₀ ⟨Submodule.sub_mem _ (r.bay_anti f σ l (h s)) (h t), by
      simpa using Submodule.sub_mem _ (g t) (r.bay_anti f σ l (g s))⟩
  obtain ⟨x,m⟩ := o.complete v b seq
  refine ⟨x,?_,?_⟩
  · rw [dark, Submodule.mem_iInf]; intro t
    simpa using Submodule.add_mem _ (r.tail_bay f σ (m t)) (h t)
  · rw [dark, Submodule.mem_iInf]; intro t
    simpa using Submodule.sub_mem _ (g t) (r.tail_bay f σ (m t))

end Port
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
