module

public import OAI.NumberTheory.BSD.C11.GradeColumn.Grades
public import OAI.NumberTheory.BSD.C11.GradeColumn.Thick
public import OAI.NumberTheory.BSD.C11.Mural.Prod

/-!
# Grading preserves the binary addition rule, and integral maps
-/

public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

open C11.GradeColumn

variable {C : Stage} {X Y X' Y' : C.Obj}
variable {ι : Type} [PartialOrder ι]

namespace Mural.Tracks

variable [Finite ι] {m : Mural ι X X'} {n : Mural ι Y Y'} {f : X ⟶ₒ Y} {g : X' ⟶ₒ Y'}

lemma back_graph (h : m.Tracks n id f g) (i : ι) :
    (m.prod n).back i g.graph = thick f (m.net.hi i) (n.net.lo i) := by
  apply Cut.ext
  rintro ⟨x, y⟩
  simp only [Mural.mem_back, Hom.mem_graph, Mural.ink_prod, mem_thick]
  constructor
  · rintro ⟨⟨z, w⟩, e, h₁, h₂⟩
    change g z = w at e
    subst w
    refine ⟨h₁.mem_hi, n.ker_ink.mp ?_⟩
    simpa using h₂.sub (h h₁)
  · rintro ⟨hx, hy⟩
    obtain ⟨z, h₁⟩ := m.dom_ink.mpr hx
    refine ⟨(z, g z), rfl, h₁, ?_⟩
    simpa using (n.ker_ink.mpr hy).add (h h₁)

lemma split_graph (h : m.Tracks n id f g) : (m.prod n).Split g.graph := by
  have t : m.Tracks m id X.id X'.id := fun _ _ _ s => s
  have : g.graph = (X'.id.prod g).map ⊤ := Cut.ext fun p => by
    rw [Hom.mem_graph, Hom.mem_map]
    exact ⟨fun hp => ⟨p.1, trivial, Prod.ext rfl hp⟩, by rintro ⟨x, _, rfl⟩; rfl⟩
  rw [this]
  exact (t.prod h).split_map m.split_top

end Mural.Tracks

namespace C11.GradeColumn.Bipair

variable [C.Full]
variable {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ×ₒ Y).Cut}
variable (h : Bipair D E F)
include h

lemma flat_prodCut {N : Net ι X.Cut} {M : Net ι Y.Cut}
    (hn : N.Flat D) (hm : M.Flat E) :
    (N.prodCut M).Flat F := by
  have r (s) : F.reg (N.prodCut M s) :=
    (h.reg_prod ..).mpr ⟨hn.reg _, hm.reg _⟩
  have d (s) : F.d (N.prodCut M s) = D.d (N s) + E.d (M s) :=
    h.d_prod (hn.reg _) (hm.reg _)
  constructor
  intro s t
  refine ⟨r s, r t, ?_⟩
  rw [← map_inf, ← map_sup, d,d,d,d, add_add_add_comm, hn.eq, hm.eq, add_add_add_comm]

lemma flat_prod [Finite ι] {m : Mural ι X X'} {n : Mural ι Y Y'}
    (hm : m.net.Flat D) (hn : n.net.Flat E) : (m.prod n).net.Flat F :=
  h.flat_prodCut hm hn

variable [Fintype ι] {m : Mural ι X X'} {n : Mural ι Y Y'} {q : ι → ℝ}
variable {D' : Degree X'.Cut} {E' : Degree Y'.Cut} {F' : Degree (X' ×ₒ Y').Cut}
variable (hD : D.Grades D' m q) (hE : E.Grades E' n q) (hF : F.Grades F' (m.prod n) q)

include hD hE hF

lemma extd_grades {u : X'.Cut} {v : Y'.Cut} {w : (X' ×ₒ Y').Cut}
    (hs : (m.prod n).Split w ↔ m.Split u ∧ n.Split v)
    (hd : ∀ i, F.extd ((m.prod n).back i w) = D.extd (m.back i u) + E.extd (n.back i v))
    (hl : ∀ i, len ((m.prod n).back i w) = len (m.back i u) + len (n.back i v)) :
    F'.extd w = D'.extd u + E'.extd v := by
  have r : F'.reg w ↔ D'.reg u ∧ E'.reg v := by
    simp only [hD.reg, hE.reg, hF.reg, hs, unpack_reg (hd _), forall_and]
    exact and_and_and_comm
  by_cases hw : F'.reg w
  · obtain ⟨hu, hv⟩ := r.mp hw
    rw [F'.extd_eq hw, D'.extd_eq hu, E'.extd_eq hv, ← WithBot.coe_add,
      WithBot.coe_eq_coe, hF.d hw, hD.d hu, hE.d hv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [unpack (hd i) (((hD.reg _).mp hu).2 i) (((hE.reg _).mp hv).2 i), hl,
      Mural.net_prod, Net.prodCut_lo, Cut.len_prod,
      h.d_prod (hD.flat.reg_lo _) (hE.flat.reg_lo _)]
    ring
  · rw [← Degree.extd_ne_bot, not_ne_iff] at hw
    rw [← Degree.extd_ne_bot, ← Degree.extd_ne_bot, ← Degree.extd_ne_bot,
        ← WithBot.add_ne_bot] at r
    exact hw.trans (not_ne_iff.mp (r.not.mp (not_ne_iff.mpr hw))).symm

lemma grades : Bipair D' E' F' :=
  fun _ _ => h.extd_grades hD hE hF (m.split_prod n ..)
    (fun _ => by rw [Mural.back_prod, h]) (fun _ => by rw [Mural.back_prod, Cut.len_prod])

lemma integral_grades {f : X ⟶ₒ Y} {g : X' ⟶ₒ Y'} (ht : m.Tracks n id f g)
    (hi : F.extd f.graph = D.extd ⊤) :
    F'.extd g.graph = D'.extd ⊤ := by
  rw [← add_zero (D'.extd ⊤), ← E'.extd_bot]
  refine h.extd_grades hD hE hF
    (iff_of_true ht.split_graph ⟨m.split_top, n.split_bot⟩) ?_ ?_
  · intro i
    rw [ht.back_graph, Mural.back_top, Mural.back_bot]
    exact h.extd_thick _ _ _ hi
  · intro i
    rw [ht.back_graph, Mural.back_top, Mural.back_bot, len_thick]

end C11.GradeColumn.Bipair
end OAI.NumberTheory.BSD
