module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Short.Anti

/-!
# Residue maps in slot cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R : Type} [Ring R]
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D)
variable {K L M N : Set D} {a b c d e f g : D} {i j k : ℤ}

/-- The conditions to define `delta`. -/
structure Row (K L : Set D) (d e : D) : Prop where
  sub : K ⊆ L
  le : d ≤ e
  short : Short (F.up K le) (F.res sub e)

open scoped Classical in
/-- Residue at an extra regular cut. Used when `F.Row K L d e` (typically `L` obtained
by inserting a regular cut `e-d` on K) and `i+1=j`; zero otherwise. -/
def delta (K L : Set D) (d e : D) (i j : ℤ) :
    (F.slot L e).H i →ₗ[R] (F.slot K d).H j :=
  if h : F.Row K L d e ∧ i+1 = j then h.1.short.δ i j h.2 else 0

namespace Row

variable {F} (r : F.Row K L d e) (hij : i+1 = j)
include r hij

theorem delta_eq : F.delta K L d e i j = r.short.δ i j hij :=
  dite_eq_left ⟨r, hij⟩

theorem exact_res_delta : Exact ((F.res r.sub e).H i) (F.delta K L d e i j) := by
  rw [r.delta_eq hij]
  exact r.short.exact_H_δ i j hij

theorem exact_delta_up : Exact (F.delta K L d e i j) ((F.up K r.le).H j) := by
  rw [r.delta_eq hij]
  exact r.short.exact_δ_H i j hij

theorem delta_inj (h : (F.slot K e).Van i) : Injective (F.delta K L d e i j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (r.exact_res_delta hij x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

theorem delta_surj (h : (F.slot K e).Van j) : Surjective (F.delta K L d e i j) :=
  fun x => (r.exact_delta_up hij x).mp (Subsingleton.elim ..)

theorem nat {G : Fabric R D} (s : G.Row M N f g)
    (u : F.slot K d ⟶d G.slot M f)
    (v : F.slot K e ⟶d G.slot M g)
    (w : F.slot L e ⟶d G.slot N g)
    (hu : ∀ x, (G.up M s.le).f (u.f x) = v.f ((F.up K r.le).f x))
    (hw : ∀ x, (G.res s.sub g).f (v.f x) = w.f ((F.res r.sub e).f x)) (x) :
    G.delta M N f g i j (w.H i x) = u.H j (F.delta K L d e i j x) := by
  rw [s.delta_eq hij, r.delta_eq hij]
  exact r.short.δ_naturality s.short u v w hu hw i j hij x

end Row

omit [IsOrderedAddMonoid D] in
theorem To.delta_sq {F : Fabric R D} (p : Fabric.To F K d L e) (q : Fabric.To F L e N g)
    (p' : Fabric.To F K d M f) (q' : Fabric.To F M f N g) (x) :
    q.map.f (p.map.f x) = q'.map.f (p'.map.f x) := by rw [p.map_trans, p'.map_trans]

namespace Row

variable {F} (r : F.Row K L d e) (hij : i+1 = j)
include r hij

theorem delta_to (s : F.Row M N f g)
    (p : F.To K d M f) (q : F.To K e M g) (v : F.To L e N g) (x) :
    F.delta M N f g i j (v.map.H i x) = p.map.H j (F.delta K L d e i j x) :=
  r.nat hij s p.map q.map v.map
    (p.delta_sq (F.to_up M s.le) (F.to_up K r.le) q)
    (q.delta_sq (F.to_res s.sub g) (F.to_res r.sub e) v) x

theorem delta_up (s : F.Row K L f g)
    (p : d ≤ f) (q : e ≤ g) (x) :
    F.delta K L f g i j ((F.up L q).H i x) = (F.up K p).H j (F.delta K L d e i j x) :=
  r.delta_to hij s (F.to_up K p) (F.to_up K q) (F.to_up L q) x

theorem delta_res (s : F.Row M N d e)
    (p : K ⊆ M) (q : L ⊆ N) (x) :
    F.delta M N d e i j ((F.res q e).H i x) = (F.res p d).H j (F.delta K L d e i j x) :=
  r.delta_to hij s (F.to_res p d) (F.to_res p e) (F.to_res q e) x

end Row

/-- Slot extension by a regular cut. -/
structure Pierce (K L : Set D) (a : D) : Prop where
  monic : F.Monic K a
  ins : insert a K = L

namespace Pierce

variable {F} (p : F.Pierce K L a)
include p

theorem sub : K ⊆ L := p.ins ▸ Set.subset_insert _ _

theorem mem : a ∈ L := p.ins ▸ Set.mem_insert _ _

theorem nonneg : 0 ≤ a := p.monic.nonneg

theorem ses (h : d+a = e) :
    SES (F.up K (show d ≤ e from h ▸ le_add_of_nonneg_right p.nonneg)).f
      (F.res p.sub e).f := by
  have hl := p.ins
  subst L
  have hd : d = e - a := by rw [← h, add_sub_cancel_right]
  subst d
  exact p.monic.ses e

theorem row (h : d+a = e) : F.Row K L d e :=
  ⟨p.sub, h ▸ le_add_of_nonneg_right p.nonneg, Short.ofSES (p.ses h)⟩

theorem add (d) : F.Row K L d (d+a) := p.row rfl

theorem sub_row (e) : F.Row K L (e-a) e := p.row (sub_add_cancel ..)

/-- Residues for two regular cuts anticommute. -/
theorem delta_anti (q : F.Pierce K M b) (s : F.Pierce L N b) (t : F.Pierce M N a)
    (he : d+a = e) (hf : d+b = f) (hg : e+b = g)
    (hij : i+1 = j) (hjk : j+1 = k) (x : (F.slot N g).H i) :
    F.delta K L d e j k (F.delta L N e g i j x)
      = -F.delta K M d f j k (F.delta M N f g i j x) := by
  have fg : f+a = g := by rw [← hf, add_right_comm, he, hg]
  rw [(p.row he).delta_eq hjk, (q.row hf).delta_eq hjk, (s.row hg).delta_eq hij,
    (t.row fg).delta_eq hij]
  refine (p.row he).short.δ_anti (p.row fg).short (t.row fg).short
    (q.row hf).short (q.row hg).short (s.row hg).short ?_ ?_ ?_ ?_ i j k hij hjk x
  · intro z
    rw [up_up, up_up]
  · intro z
    rw [res_up]
  · intro z
    rw [res_up]
  · exact (F.to_res p.sub g).delta_sq (F.to_res s.sub g) (F.to_res q.sub g) (F.to_res t.sub g)

end Pierce

theorem Monic.pierce {F : Fabric R D} (h : F.Monic K a) :
    F.Pierce K (insert a K) a := ⟨h, rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
