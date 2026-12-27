module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Put
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AddOn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.DisplayEta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EtaCoherence

/-! # Coordinate displays with background -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch SharedCat
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

lemma stitch_addOn (x : Wrd I) (bg : Option (Wrd I)) :
    Stitch (S.addOn x bg) (S.eta (bg.getD 1)) (S.eta (x.onRight bg))
      (x.pairRight bg) := by
  cases bg
  · constructor
    · funext i
      apply Units.ext
      change (((S.basis x).tensor (S.basis 1)).reindex (Equiv.prodPUnit _) i).val =
        (S.basis x i).val
      rw [basis_one]
      ext a b : 1
      change (S.basis x i).val a b * (1 : Matrix Unit Unit S.per.L) () () = _
      simp
    · intro k hk l hl hkl a b
      change ((S.eta x).out k hk a).comp ((S.eta 1).out l hl b) =
        ((S.eta x).out _ hkl a).relax _
      rw [S.eta_one_out]
      have h := (S.eta x).relax_out (k' := k+l) le_self_add hk a
      rw [← h, Sat.relax_comp_right, Sat.comp_id, Sat.relax_relax, Sat.relax_relax]
  · exact S.stitch_attach_eta ..

private lemma reading {x y : Wrd I} {d : STw p I} {f : Sat (S.X x) (S.X y) d}
    {M : Matrix y.ι x.ι (ZMod (p.val ^ S.n))}
    {k l} (hx : (S.basis x).Clears k) (hy : (S.basis y).Clears l)
    (hd : (S.net.cost k).val ≤ d + (S.net.cost l).val)
    (N : Matrix y.ι x.ι ℤ) (hc : N.map (Int.castRingHom _) = M)
    (h : ∀ j, f.comp ((S.eta y).out l hy j) =
      (∑ i, N j i • (S.eta x).out k hx i).relax hd) :
    S.DisplayX f M := by
  rw [displayX_iff_η hx hy]
  have hd' : (S.net.cost k).val ≤ d + (S.net.cost l).val + 0 := by simpa
  refine ⟨N,hc,0,(STw.fog p I).zero_mem,hd',fun j => .ctor hd' ?_⟩
  rw [h,Sat.relax_relax]

variable (x : Wrd I) (bg : Option (Wrd I))

lemma displayX_addOn_out (k hk a) :
    S.DisplayX ((S.addOn x bg).out k hk a) (x.take bg _ a) := by
  have h := S.stitch_addOn x bg
  obtain ⟨l,hl⟩ := (S.basis (bg.getD 1)).clear
  refine S.reading (h.clear hk hl) hl (S.net.cost_split k l) (x.take bg ℤ a) (x.map_take ..) ?_
  intro j
  rw [h.out]
  congr 1
  simp

lemma displayX_addOn_back (m hm a) :
    S.DisplayX ((S.addOn x bg).back m hm a) (x.put bg _ a) := by
  have h := S.stitch_addOn x bg
  obtain ⟨l,hl⟩ := (S.basis (bg.getD 1)).clear
  obtain ⟨k,hk⟩ := (S.basis x).clear
  have hd : (S.net.cost l).val ≤ (S.net.cost m).val + (S.net.cost (k+l)).val :=
    (S.net.cost_mono le_add_self).trans (le_add_of_nonneg_left (S.net.cost m).2)
  refine S.reading hl (h.clear hk hl) hd (x.put bg ℤ a) (x.map_put ..) ?_
  intro j
  obtain ⟨⟨b,c⟩,rfl⟩ := (x.pairRight bg).surjective j
  have e := Sat.assoc ((S.addOn x bg).back m hm a) ((S.addOn x bg).out k hk b)
    ((S.eta (bg.getD 1)).out l hl c)
  rw [Splice.back_out, h.out, Sat.relax_comp_right, Sat.relax_relax] at e
  have le : (S.net.cost m).val + (S.net.cost k).val + (S.net.cost l).val ≤
      (S.net.cost m).val + (S.net.cost (k+l)).val := by
    rw [S.net.cost_add, add_assoc]
    exact le_rfl
  have e' := congrArg (Sat.relax · le) e.symm
  rw [Sat.relax_relax] at e'
  refine e'.trans ?_
  split
  · next eq =>
      rw [Sat.relax_comp_left, Sat.id_comp, Sat.relax_relax, Sat.relax_relax]
      simp [eq]
  · next ne =>
      rw [Sat.zero_comp]
      simp [Ne.symm ne, Sat.relax_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
