module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Line

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

section
variable {I : NSA.Obj.{0}} [D.Small I] [G.Small I]
variable (u : I → (on h X R).Sub)

/-- Meet via product and diagonal pullback (for legal families). -/
def inter : (on h X R).Sub :=
  (run h X (diag I R)).preimage
    ((onPi h X (fun _ : I => R) (by legal)).hom.preimage (.pi u))

@[legal] lemma legal_inter : Legal (@inter D G kx C h X) := by unfold inter; legal

lemma tight_inter (t : ∀ i, p.Tight (u i)) (hu : Legal u := by legal) :
    p.Tight (inter u) :=
  p.tight_preimage _ (p.tight_pi (by legal) hu t)

lemma mem_inter (a : (on h X R).El ⊤) (hu : Legal u) :
    a ∈ₕ inter u ↔ ∀ i, a ∈ₕ u i := by
  rw [inter,Hom.mem_preimage,Hom.mem_preimage,Obj.Sub.mem_pi]
  apply forall_congr'; intro i
  rw [←run_eval, ←Hom.comp_apply,←run_comp,diag,eval_tuple,run_id,Hom.id_apply]
  all_goals legal
end

variable (l : Line R)

/-- Solution cut on variables indexed by line. -/
def sol (g : File p) : (on h X R).Sub :=
  haveI := rows_small g.prop.1
  haveI := (rows_small g.prop.1).mono h
  inter fun i => test l ⟨rowList g.val i, g.prop.2 _ (row_mem ..)⟩

@[legal] lemma legal_sol : Legal (@sol D G kx C h X p) := by unfold sol; legal

lemma tight_sol (g : File p) : p.Tight (sol l g) := by
  have := rows_small g.prop.1
  have := (rows_small g.prop.1).mono h
  unfold sol; exact tight_inter _ (fun i => tight_test ..)

lemma mem_sol {g : File p} {a : (on h X R).El ⊤} :
    a ∈ₕ sol l g ↔ ∀ c : Safe p, c.val ∈ g.val → a ∈ₕ test l c := by
  have := rows_small g.prop.1
  have := (rows_small g.prop.1).mono h
  rw [sol,mem_inter] <;> try legal
  constructor
  · rintro h ⟨c,_⟩ m
    obtain ⟨i,e⟩ := row_onto m
    change _ = c at e; subst c
    exact h i
  · exact fun h i => h _ (row_mem ..)

def nullFile (p : Plate h X) : File p := ⟨⊥,(budget p).ok_bot⟩

/-- Union of guards. -/
def merge (g k : File p) : File p := ⟨_,g.prop.sup k.prop⟩

/-- Singleton constraint. -/
def unit (c : Safe p) : File p := ⟨_,((budget p).ok_only _).mpr c.prop⟩

lemma sol_anti {g k : File p} (e : g ≤ k) : sol l k ≤ sol l g := by
  rw [Obj.Sub.le_iff]
  intro x hx
  rw [mem_sol] at hx ⊢
  exact fun c h => hx c (e h)

lemma sol_null : sol l (nullFile p) = ⊤ := by
  ext; simp [mem_sol,nullFile]

lemma sol_merge (g k : File p) : sol l (merge g k) = sol l g ⊓ sol l k := by
  ext; simp [mem_sol,merge,or_imp,forall_and]

lemma sol_unit (c : Safe p) : sol l (unit c) = test l c := by
  ext; simp [mem_sol,unit,Subtype.val_inj]

lemma mem_test (a : (on h X R).El ⊤) (c : Safe p)
    (x : Sigil p A) {r : Sensor (port A)} {d}
    (e : see r d x.val = c.val) :
    a ∈ₕ test l c ↔ scan l x a ∈ₕ body p A r := by
  rw [test_eq _ _ _ e,Hom.mem_preimage]

lemma seen {a : (on h X R).El ⊤} {g : File p}
    (x : Sigil p A) {r : Sensor (port A)} {d}
    (s : see r d x.val ∈ g.val) (ha : a ∈ₕ sol l g) :
    scan l x a ∈ₕ body p A r :=
  (mem_test l a ⟨_,g.prop.2 _ s⟩ x rfl).mp ((mem_sol l).mp ha _ s)

lemma sol_pre (m : Line T) (g : File p) (f : on h X T ⟶ₕ on h X R)
    (nat : ∀ c : Safe p, c.val ∈ g.val → scan m (parse c) = (scan l (parse c)).comp f) :
    sol m g = f.preimage (sol l g) := by
  ext
  rw [Hom.mem_preimage,mem_sol,mem_sol]
  apply forall_congr'; intro c
  apply imp_congr_right; intro s
  rw [test,test,nat c s,Hom.mem_preimage,Hom.mem_preimage,Hom.comp_apply]

end OAI.NumberTheory.EllipticRank.PlateBuild
