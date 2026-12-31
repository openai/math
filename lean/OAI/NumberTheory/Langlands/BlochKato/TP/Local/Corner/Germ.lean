module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Probe
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Reduction
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Fresh
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Square

/-!
# Corner: patch system

Germ equality means equal action on beams locally. In particular,
if germ vanishes everywhere, by phase compactness we can arrange beam
vanishing uniformly, and then apply window detection, giving
invisibility of the word.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

open Filter Topology
variable {p : ℕ} [Fact p.Prime]

private def relation (D : ℝ) (x : Ray p) : RingCon (ScriptWord p) where
  r a b := ∀ᶠ T in near D x, ∀ s, T.Beam s → ∀ c, T.run a (s c) = T.run b (s c)
  iseqv := by exact {
    refl := fun _ => Eventually.of_forall (fun _ _ _ _ => rfl)
    symm := fun h => h.mono (fun _ e _ k _ => (e _ k _).symm)
    trans := fun g h => (g.and h).mono (fun _ e _ k _ => (e.1 _ k _).trans (e.2 _ k _))
  }
  add' := by
    intro _ _ _ _ g h
    filter_upwards [g,h] with T i j s k c
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,i _ k,j _ k]
  mul' := by
    intro a b c d g h
    filter_upwards [g,h,near.comm D x d] with T i j e s k z
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,j _ k]
    exact i _ (k.map e) z

def patch (D : ℝ) : Patching (Ray p) (ScriptWord p) where
  germ x := (relation D x).Quotient
  at_ x := (relation D x).mk'
  closed a := by
    suffices IsOpen {x | (relation D x).mk' a = 0} from this.isClosed_compl
    have e (x) : (relation D x).mk' a = 0 ↔ (relation D x) a 0 := by
      rw [← map_zero (relation D x).mk']
      exact RingCon.eq _
    exact isOpen_iff_mem_nhds.mpr fun x h =>
      (near.locally ((e x).mp h)).mono fun y k => (e y).mpr k

variable {D E : ℝ} {x : Ray p} {a b : ScriptWord p}

abbrev germ (D : ℝ) (x : Ray p) := (patch D).at_ x

theorem germ_eq :
    germ D x a = germ D x b ↔
      ∀ᶠ T in near D x, ∀ s, T.Beam s → ∀ c, T.run a (s c) = T.run b (s c) :=
  (relation D x).eq

theorem germ_persist (le : D ≤ E) (h : germ E x a = germ E x b) :
    germ D x a = germ D x b :=
  germ_eq.mpr (near.mono le (germ_eq.mp h))

theorem bit (D : ℝ) (x : Ray p) (U : Spot p) [Decidable (x.face ∈ U)] :
    germ D x (ScriptWord.bit U) = if x.face ∈ U then 1 else 0 := by
  classical
  split_ifs with h
  · rw [← map_one (germ D x),germ_eq]
    filter_upwards [near.spot D x h] with T u s _ c
    rw [map_one,Probe.run,ScriptWord.localEval_bit,ite_eq_left (u T.mem)]
  · rw [← map_zero (germ D x),germ_eq]
    filter_upwards [near.spot D x (U:=Uᶜ) h] with T u s _ c
    rw [map_zero,Probe.run,ScriptWord.localEval_bit,ite_eq_right (show T.face ∉ U from u T.mem)]

private theorem centers {f : Face p} {U : Spot p} (m : f ∈ U) (k : ℕ) :
    Nonempty (Centers (U.lens D) k) := by
  obtain ⟨c,z,close,apart⟩ := center_grid p k
  refine ⟨c,z,?_,?_⟩
  · intro i j h
    obtain ⟨_,u⟩ := apart i j h
    exact unit m u
  · intro i j
    rw [add_comm, ← sub_sub]
    exact dvd_ge (close i j)

theorem detects (h : ∀ x, germ D x a = 0) : ¬a.Visible D := by
  rintro ⟨w,vis⟩
  have k (x) := germ_eq.mp ((h x).trans (map_zero (germ D x)).symm)
  obtain ⟨n,U,u,e⟩ := near.uniform k w
  obtain ⟨V,l,m,F,M,add,module,P,deep,j,t,ne⟩ := vis U u
  let W : Window (V.lens D) := ⟨F,M,P,deep,j,t⟩
  let probe := fun L => (⟨V,w,m,D,W,L⟩ : Probe p)
  obtain ⟨r,hr⟩ := a.exists_level
  apply ne
  refine W.zero (Fact.out : p.Prime).two_le (centers m) (m:=r) (n:=n) ?_ ?_
  · -- need dummy label for comm
    intro i hi
    obtain ⟨t,_,fit⟩ := fresh 0 (10+1)
    exact (probe ⟨t,10,1,zero_lt_one,(mul_one _).le,fit⟩).comm (s:=Set.Iic r) hi.not_ge hr
  · intro L fine s beam b
    have i := e (probe L) le_rfl fine l s beam b
    rw [map_zero] at i
    exact i

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
