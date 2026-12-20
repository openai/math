module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Canon
import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Breaking a map into fringes

Given a finite cover of the source by cuts, and a map killing
the overlaps (each cut's intersection with the sum of all
others), decompose the map accordingly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Sheet

variable {C : Sheet}

section Binary

variable {f : C.Arr} {u v : C.Cut}

variable [C.Reg] [C.Coker]

private theorem incl_proj_epi (X : C.Ob) (cov : u ⊔ v = X.full) :
    (X.proj v ⊚ X.incl u).Epi := by
  have hx : u ≤ X.full := cov ▸ le_sup_left
  rw [Arr.Epi, Arr.im_comp, Ob.im_incl hx, Arr.tgt_comp,
    ← (X.epi_proj v).im, ← Arr.map_full (X.src_proj v), ← cov,
    Arr.map_sup, Ob.map_proj_self, sup_bot_eq]

private theorem incl_proj_ker (cov : u ⊔ v = f.src.full) (kill : u ⊓ v ≤ f.ker) :
    (f.src.proj v ⊚ f.src.incl u).ker ≤ (f ⊚ f.src.incl u).ker := by
  rw [Arr.ker_comp (by simp), Arr.ker_comp (by simp),
    Ob.ker_proj (cov ▸ le_sup_right)]
  intro x hx
  exact ⟨hx.1, kill ⟨Ob.incl_apply_mem .., hx.2⟩⟩

/-- Contribution on u; zero on v. -/
def shard (f : C.Arr) (u v : C.Cut) :=
  (f ⊚ f.src.incl u).outOf (f.src.proj v ⊚ f.src.incl u) ⊚ f.src.proj v

private theorem shard_apply (cov : u ⊔ v = f.src.full) (kill : u ⊓ v ≤ f.ker)
    {x} (hx : x ∈ u) :
    shard f u v x = f x := by
  rw [← Ob.im_incl (show u ≤ f.src.full from cov ▸ le_sup_left)] at hx
  obtain ⟨y,_,rfl⟩ := Arr.mem_im.mp hx
  exact Arr.outOf_apply_apply (incl_proj_epi _ cov) (by rfl) (incl_proj_ker cov kill) y

private theorem shard_zero {x} (hx : x ∈ v) :
    shard f u v x = 0 := by
  rw [shard, Arr.comp_apply, Ob.proj_apply_eq_zero _ hx]
  exact map_zero _

end Binary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def others (u : ι → C.Cut) (i : ι) :=
  Finset.univ.sup fun j : {j // j ≠ i} => u j

structure Fringe (f : C.Arr) (u : ι → C.Cut) : Prop where
  cover : Finset.univ.sup u = f.src.full
  kill (i) : u i ⊓ others u i ≤ f.ker

def piece [C.Reg] [C.Coker] (f : C.Arr) (u : ι → C.Cut) (i : ι) :=
  shard f (u i) (others u i)

namespace Fringe
variable {f : C.Arr} {u : ι → C.Cut} (h : Fringe f u)

private theorem le_others {i j} (hne : j ≠ i) :
    u j ≤ others u i :=
  Finset.le_sup (f := fun j : {j // j ≠ i} => u j)
    (Finset.mem_univ ⟨j,hne⟩)

include h

private theorem le (i) : u i ≤ f.src.full :=
  (Finset.le_sup (Finset.mem_univ i)).trans_eq h.cover

private theorem cov (i) : u i ⊔ others u i = f.src.full := by
  apply le_antisymm
  · exact sup_le (h.le i) (Finset.sup_le fun j _ => h.le j)
  rw [← h.cover]
  refine Finset.sup_le fun j _ => ?_
  rcases eq_or_ne j i with rfl|hne
  · exact le_sup_left
  exact (le_others hne).trans le_sup_right

/-- Test on the generating cuts. -/
private theorem test {p q : C.Arr} {Y : C.Ob}
    (hp : p :ₒ f.src ⟶ Y) (hq : q :ₒ f.src ⟶ Y)
    (same : ∀ i, ∀ x ∈ u i, p x = q x) :
    p = q := by
  have e : f.src.full ≤ (p-q).ker := by
    rw [← h.cover]
    refine Finset.sup_le fun i _ x hx => ?_
    rw [Arr.mem_ker, Arr.src_sub, hp.src, Arr.sub_apply (hp.par hq), same i x hx]
    exact ⟨h.le i hx, sub_self _⟩
  exact hp.ext hq fun _ hx =>
    sub_eq_zero.mp (Arr.sub_apply (hp.par hq) _ ▸ (Arr.mem_ker.mp (e hx)).2)

variable [C.Reg] [C.Coker]

private theorem action (i) {j x} (hx : x ∈ u j) :
    piece f u i x = if i = j then f x else 0 := by
  split
  · subst j
    exact shard_apply (h.cov i) (h.kill i) hx
  next ne => exact shard_zero (le_others (Ne.symm ne) hx)

set_option linter.unusedSectionVars false in
theorem typed (i) : piece f u i :ₒ f.src ⟶ f.tgt := by
  simp [piece, shard]

theorem sum : f.src.sumAll f.tgt (piece f u) = f := by
  refine h.test ⟨rfl,rfl⟩ (Arr.on_self f) ?_
  intro j x hx
  rw [Ob.sumAll_apply h.typed]
  simp only [h.action _ hx]
  exact Finset.sum_ite_eq' _ _ _ |>.trans (ite_eq_left (Finset.mem_univ j))

theorem range (i) : (piece f u i).im ≤ f.map (u i) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Arr.mem_im.mp hy
  rw [(h.typed i).src, ← h.cov i] at hx
  obtain ⟨z,hz,w,hw,rfl⟩ := Cut.mem_sup.mp hx
  have off : piece f u i w = 0 := shard_zero hw
  rw [map_add, off, add_zero, h.action _ hz, ite_eq_left rfl]
  exact f.mem_map_of_mem hz

/-- Naturality of decomposition. In particular each piece
takes kernel of the first map to kernel of the second. -/
theorem natural {f' : C.Arr} {u' : ι → C.Cut}
    (h' : Fringe f' u')
    {s t : C.Arr}
    (hs : s :ₒ f.src ⟶ f'.src)
    (ht : t :ₒ f.tgt ⟶ f'.tgt)
    (square : t ⊚ f = f' ⊚ s)
    (carry : ∀ i, s.map (u i) ≤ u' i)
    (i) :
    t ⊚ piece f u i = piece f' u' i ⊚ s := by
  refine h.test (ht.comp (h.typed i)) ((h'.typed i).comp hs) ?_
  intro j x hx
  rw [Arr.comp_apply, h.action _ hx,
    Arr.comp_apply, h'.action _ (carry j (s.mem_map_of_mem hx))]
  split
  · exact Arr.congr_apply square x
  · exact map_zero _

theorem map_ker {f' : C.Arr} {u' : ι → C.Cut}
    (h' : Fringe f' u')
    {s t : C.Arr}
    (hs : s :ₒ f.src ⟶ f'.src)
    (ht : t :ₒ f.tgt ⟶ f'.tgt)
    (square : t ⊚ f = f' ⊚ s)
    (carry : ∀ i, s.map (u i) ≤ u' i)
    (i) :
    (piece f u i).map s.ker ≤ t.ker := by
  refine Arr.map_le_iff_inf_le_comap.mpr (inf_le_left.trans ?_)
  rw [← Arr.ker_comp ((h.typed i).tgt.trans ht.src.symm),
    h.natural h' hs ht square carry]
  exact Arr.ker_le_ker_comp ..

end Fringe
end OAI.NumberTheory.BSD.RADCOM.C14.Detect
