module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Add
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.SharpRapid
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RapidAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Ticket.Ticket

/-!
# Rank after parallel resets

In a sprout, index the new leaves by a finite type and fix a valid
reset on each, via mutually compatible tickets (attachments among
the original vertices). On a sector of the original test where all
gates are active, the rank after the complementary projections is
given by multiplying the rank on the original by the product of
mass-excess factors.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.CubeRack

open CategoryTheory P3.Stars P4 Depth Depth.RankCat Ballast

variable {r : Rack} {M : Type} {W : M → Window} {β : ℝ}
variable {ι : Type*}

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {X : Pond r.domain W C}

open scoped Classical

variable {b a : Test r}

def p (X : Pond r.domain W C) (t : ι → Ticket M) (a : Test r) (i : ι) : X.obj a ⟶ X.obj a :=
  if h : (t i).Ok W a then Ticket.reset X h else 0

structure Stage (W : M → Window) (b : Test r) (t : ι → Ticket M)
    (w : ι → Window) (a : Test r) (s : Finset ι) : Prop where
  sprout : b.Sprout a
  ok (i) : i ∈ s → (t i).Ok W a
  wind (i) : i ∈ s → a.wind (t i).j = w i
  cover : ∀ j ∈ a.face, j ∉ b.face → ∃ i ∈ s, (t i).j = j

variable {t : ι → Ticket M} {w : ι → Window} {A : Set (ℝ → ℝ)}

lemma Stage.drop {s} (h : Stage W b t w a s) (apart : Pairwise fun i k => (t i).Apart (t k))
    {i} (hi : i ∈ s) (hex : (t i).j ∉ b.face) :
    Stage W b t w (a.erase (h.ok i hi).leaf) (s.erase i) where
  sprout := h.sprout.erase _ hex
  ok k hk := by
    obtain ⟨ne,hk⟩ := Finset.mem_erase.mp hk
    exact (h.ok k hk).drop (a.graft_erase _) (apart ne).ne (apart ne).left
  wind k hk := h.wind k (Finset.mem_erase.mp hk).2
  cover j hj ne := by
    obtain ⟨hj',hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨k,hk,e⟩ := h.cover j hj ne
    exact ⟨k,Finset.mem_erase.mpr ⟨by rintro rfl; exact hj' e.symm,hk⟩,e⟩

lemma scheme (x : CubeRack β X) (apart : Pairwise fun i k => (t i).Apart (t k))
    (extra : ∀ i, (t i).j ∉ b.face)
    (hs : IsSector b.face A) (sub : ∀ i, A ⊆ (t i).region r) :
    Scheme X.obj (fun a => X.cut a A) (p X t)
      (rk (X.cut b A)) (fun i => (w i).mass / β) (Stage W b t w) where
  bottom {a} h := by
    have incl : a.face ⊆ b.face := by
      intro j hj
      by_contra hj'
      simpa using h.cover j hj hj'
    rw [x.sprout_rank h.sprout hs,
      Finset.sdiff_eq_empty_iff_subset.mpr incl, Finset.prod_empty,mul_one]
  diag {a s} h := {
    idem := x.laws.toLaws.cut_idem (hs.mono h.sprout.sub)
    square := by
      intro i hi
      rw [p, _root_.dite_eq_left (h.ok i hi)]
      exact Ticket.reset_idem x.laws _
    fix := by
      intro i hi
      rw [p, _root_.dite_eq_left (h.ok i hi)]
      exact (Ticket.reset_cut x.laws _
        (hs.mono (h.sprout.erase (h.ok i hi).leaf (extra i)).sub)).symm
    comm := by
      intro i hi k hk
      by_cases e : i = k
      · rw [e]
      rw [p, p, _root_.dite_eq_left (h.ok i hi), _root_.dite_eq_left (h.ok k hk)]
      exact Ticket.reset_comm x.laws _ _ (apart e)
  }

  step {a s i} h hi := by
    let ok := h.ok i hi
    let g := Test.graft_erase a ok.leaf
    have h' := h.drop apart hi (extra i)
    have hs' := hs.mono h'.sprout.sub
    refine ⟨_,h',?_,X.arr g.le, Ticket.run X ok g, x.laws.toLaws.cut_arr _ hs',?_,?_,?_⟩
    · rw [x.leafMass g hs', h.wind i hi]
    · rw [Ticket.section_run x.laws]
      exact (x.laws.toLaws.proj _).comp_of_subset hs' (ok.clip g).sector (sub i)
    · rw [p, _root_.dite_eq_left ok, Ticket.reset_eq x.laws _ g]
    · intro k hk ne
      rw [p,p,_root_.dite_eq_left (h'.ok k (Finset.mem_erase.mpr ⟨ne,hk⟩)),_root_.dite_eq_left (h.ok k hk)]
      exact Ticket.reset_arr x.laws _ _ g.restrict

variable [Fintype ι]

/-- Rank after the product of complementary resets. -/
public lemma rk_reset_compl [RankAdd C] (x : CubeRack β X)
    (e : b.Sprout a) (t : ι → Ticket M) (ok : ∀ i, (t i).Ok W a)
    (apart : Pairwise fun i k => (t i).Apart (t k))
    (extra : ∀ i, (t i).j ∉ b.face)
    (cover : ∀ j ∈ a.face, j ∉ b.face → ∃ i, (t i).j = j)
    (hs : IsSector b.face A) (sub : ∀ i, A ⊆ (t i).region r) :
    rk (X.cut a A ≫ nprod (M := End _) Finset.univ (fun i => 𝟙 _ - Ticket.reset X (ok i))) =
      rk (X.cut b A) * ∏ i, ((a.wind (t i).j).mass / β - 1) := by
  have h : Stage W b t (fun i => a.wind (t i).j) a Finset.univ :=
    ⟨e,fun i _ => ok i,fun _ _ => rfl,by simpa⟩
  have eq := (scheme x apart extra hs sub).rk_product h
    (Finset.toList_toFinset _) (Finset.nodup_toList _)
  have hp : p X t a = (fun i => Ticket.reset X (ok i)) :=
    funext fun i => _root_.dite_eq_left (ok i)
  rw [hp] at eq
  exact eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.CubeRack
