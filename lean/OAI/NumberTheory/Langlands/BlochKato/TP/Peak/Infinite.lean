module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Finite

/-! Extend finite costs by supremum over sub-tables. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor

variable {X I J K : Type}

private theorem hull (F : Table X I) [Finite J] (i : J → I) :
    ∃ (K : Type) (_ : Finite K) (H : Table X K) (e : K → I) (l : J → K),
      H.Sub F e ∧ ∀ j, e (l j) = i j := by
  let B := {k : I // ∀ x, ∃ j, F.fmt.eqAt x k (i j)}
  choose c hc using fun k : B => k.2
  have : Finite B := Finite.of_injective (fun k (x : F.fmt.support) => c k x) (by
    intro k l e
    refine Subtype.ext (F.fmt.sep (fun x => ?_))
    by_cases hx : x ∈ F.fmt.support
    · have h : c k x = c l x := congrFun e ⟨x,hx⟩
      apply Format.eqAt_trans (hc k x)
      rw [h]; exact Format.eqAt_symm (hc l x)
    · exact F.fmt.on_support hx _ _)
  let v : B ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨B,this, ⟨F.fmt.pull v,F.s ∘ v, ?_,F.valid.pull v⟩, v,
    fun j => ⟨i j, fun x => ⟨j,F.fmt.eqAt_refl ..⟩⟩,
    ⟨fun _ _ _ => Iff.rfl, fun _ => rfl⟩, fun _ => rfl⟩
  intro x a b
  obtain ⟨k,h,t⟩ := F.full x a b
  refine ⟨⟨k,fun z => ?_⟩,h,t⟩
  rcases eq_or_ne z x with rfl|ne
  · exact ⟨_, Format.eqAt_trans h (hc a z)⟩
  · exact ⟨_, Format.eqAt_trans (t z ne) (hc b z)⟩

variable {x y : X} {p : Price X ℚ} {A : Type} [Ring A] [Algebra ℚ A]

namespace FiniteRates

variable (r : FiniteRates x y p A)
  {F : Table X I} {G : Table X J} {f : I → A} {g : J → A}

private theorem sample [Finite I] [Finite J] (f : I → A) {e} (h : G.Sub F e) :
    r.cost G (f ∘ e) ≤ r.cost F f := by
  simpa using r.wire (.deterministic (F := F) (G := G) (f := f) (g := f ∘ e) x y e
    (fun z j k => (h.letter z j k).mpr) (fun j => (h.score j).ge) (fun _ => rfl))

private def big (F : Table X I) (f : I → A) :=
  ⨆ (J : Type) (_ : Finite J) (G : Table X J) (e) (_ : G.Sub F e), r.cost G (f ∘ e)

private theorem upper {d : EReal}
    (h : ∀ {J} [Finite J] (G : Table X J) (e), G.Sub F e → r.cost G (f ∘ e) ≤ d) :
    r.big F f ≤ d :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun G => iSup_le fun e => iSup_le (h G e)

private theorem lower [Finite J] (f : I → A) {e} (h : G.Sub F e) :
    r.cost G (f ∘ e) ≤ r.big F f := by
  unfold big
  exact le_iSup_of_le J (le_iSup_of_le ‹_› (le_iSup_of_le G (le_iSup_of_le e
    (le_iSup_of_le h le_rfl))))

private theorem upper_add {b d : EReal}
    (h : ∀ {J} [Finite J] (G : Table X J) (e), G.Sub F e → r.cost G (f ∘ e) + b ≤ d) :
    r.big F f + b ≤ d := by
  rcases eq_or_ne b ⊥ with rfl|hb
  · simp
  rcases eq_or_ne d ⊤ with rfl|hd
  · exact le_top
  rw [← EReal.le_sub_iff_add_le (.inl hb) (.inr hd)]
  exact r.upper (fun G e k => (EReal.le_sub_iff_add_le (.inl hb) (.inr hd)).mpr (h G e k))

private theorem original [Finite I] (F : Table X I) (f : I → A) : r.big F f = r.cost F f :=
  le_antisymm (r.upper (fun _ _ h => r.sample f h)) (r.lower f
    (G := F) (e := id) ⟨fun _ _ _ => Iff.rfl,fun _ => rfl⟩)

private theorem big_face (F : Table X I) (f : I → A) {m} (hm : F.fmt.LocalSum m)
    (h : ∀ i, f i ≠ 0 → 0 ≤ m i) :
    r.big F ({i | m i = 0}.indicator f) ≤ r.big F f := by
  apply r.upper
  intro J _ G e he
  have hme : G.fmt.LocalSum (m ∘ e) :=
    hm.comp e fun z => ⟨z,fun _ _ => (he.letter ..).mpr⟩
  exact (r.face G _ hme (fun j => h (e j))).trans (r.lower f he)

private theorem big_wire {R δ} (w : Wire x y F f G g δ R) :
    r.big G g ≤ r.big F f + δ := by
  classical
  apply r.upper
  intro K _ H d hd
  let := Fintype.ofFinite K
  let U := Finset.univ.biUnion (fun k : K => w.menu (d k))
  obtain ⟨L,_,B,e,l,he,hl⟩ := hull F (fun pair : K × U => w.pick (d pair.1) pair.2)
  let M (k : K) := (w.menu (d k)).subtype (· ∈ U)
  have inm (k : K) (s : U) : s ∈ M k ↔ s.val ∈ w.menu (d k) :=
    Finset.mem_subtype
  have link k s : e (l (k,s)) = w.pick (d k) s := hl _
  refine (r.wire (R := U) ?_).trans (add_le_add (r.lower f he) le_rfl)
  refine {
    site := w.site
    menu := M
    pick k s := l (k,s)
    coeff s := w.coeff s
    left s := w.left s
    right s := w.right s
    local_menu i j h := by unfold M; rw [w.local_menu _ _ ((hd.letter ..).mpr h)]
    local_pick i j s t hs ht z h same := by
      rw [← he.letter,link,link]
      exact w.local_pick _ _ _ _ ((inm ..).mp hs) ((inm ..).mp ht)
        z ((hd.letter ..).mpr h) (fun hz => congrArg _ (same hz))
    left_one h s := w.left_one h s
    right_one h s := w.right_one h s
    fee k s hs := by
      rw [← hd.score, ← he.score, link]
      exact w.fee _ _ ((inm ..).mp hs)
    signal k := ?_
  }
  simp only [Function.comp_apply, link]
  rw [w.signal]
  refine (Finset.sum_bij (fun (s : U) _ => s.val) (fun s => (inm k s).mp)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)).symm
  intro t ht
  exact ⟨⟨t, Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _, ht⟩⟩,(inm ..).mpr ht,rfl⟩

private theorem pair_lower (F : Table X I) (G : Table X J) (f : I → A) (t : J → ℚ) :
    r.big F f + r.big G (scalar A t) ≤ r.big (F.prod G) (times f t) := by
  apply r.upper_add
  intro _ _ H d hd
  rw [add_comm]
  apply r.upper_add
  intro _ _ B e he
  change r.cost B (scalar A (t ∘ e)) + _ ≤ _
  rw [add_comm, ← r.product]
  exact r.lower (times f t) (G := H.prod B) (e := Prod.map d e)
    ⟨fun z i j => and_congr (hd.letter ..) (he.letter ..),
     fun _ => congrArg₂ _ (hd.score _) (he.score _)⟩

private theorem pair_upper (F : Table X I) (G : Table X J) (f : I → A) (t : J → ℚ) :
    r.big (F.prod G) (times f t) ≤ r.big F f + r.big G (scalar A t) := by
  apply r.upper
  intro K _ H d hd
  obtain ⟨L,_,B,e,l,he,hl⟩ := hull F (fun k => (d k).1)
  obtain ⟨L',_,B',e',l',he',hl'⟩ := hull G (fun k => (d k).2)
  let pair k := (l k, l' k)
  have h : H.Sub (B.prod B') pair := by
    constructor
    · intro z i j
      change (B.fmt.eqAt z (l i) (l j) ∧ B'.fmt.eqAt z (l' i) (l' j)) ↔ _
      rw [← he.letter, ← he'.letter, hl, hl, hl', hl']
      exact hd.letter ..
    · intro k
      change B.s (l k) + B'.s (l' k) = _
      rw [← he.score, ← he'.score,hl,hl']
      exact hd.score k
  rw [show times f t ∘ d = times (f ∘ e) (t ∘ e') ∘ pair by ext; simp [times,pair,hl,hl']]
  refine (r.sample _ h).trans ?_
  rw [r.product]
  exact add_le_add (r.lower f he) (r.lower (scalar A t) he')

include r in
public theorem grow : Nonempty (Rates x y p A) :=
  ⟨{
    cost := r.big
    wire := r.big_wire
    face := r.big_face
    scalar_eq F t := (r.original ..).trans (r.scalar_eq F t)
    product F G f t := le_antisymm (r.pair_upper F G f t) (r.pair_lower F G f t)
    finite _ _ _ h := r.upper fun G e he => (r.original ..).symm.trans_le (h G e he)
  }⟩

end FiniteRates
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
