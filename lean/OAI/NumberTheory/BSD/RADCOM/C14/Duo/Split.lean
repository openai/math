module

public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Basic
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Split
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Splitting cones

Splitting a cone by frequency at B requires splitting every generator's
subbox. We directly choose partitions of subboxes compatible with the
given frequency partition.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C14.Duo
open Sheet Coh Arr Cut Ob Cones

variable {W : Coh} [W.Here] {d : ℕ} {Λ : Type}
  {V : Vt W d Λ} {H : Hz W d Λ}
  {e k : ℝ} {A B : Box}

lemma smaller {ι : Type} [Fintype ι] {F : ι → Box} (s : B.Split F) (a : A ≤ B) :
    ∃ (κ : Type) (_ : Fintype κ) (G : κ → Box), A.Split G ∧ ∀ i, ∃ j, G i ≤ F j := by
  obtain ⟨κ,d,f,p,_,h⟩ := Band.exists_partition_compatible A.lo A.hi zero_lt_one
    (Set.finite_range (fun i => (F i).band))
  have sp := Box.split_withBand (B := A) p
  refine ⟨κ,d,_,sp,fun i => ?_⟩
  have l := (sp.le i).trans a
  obtain ⟨j,hj⟩ := Band.Partition.exists_sub s.part l.1.1 l.1.2
    (fun j => h _ ⟨j,rfl⟩ i)
  exact ⟨j,hj, by rw [s.thick]; exact l.2⟩

lemma Allows.sub {x y : Depth d} (h : Allows e k B x y) (a : A ≤ B) : Allows e k A x y :=
  ⟨h.vx,h.hy,fun t ht => h.le t ⟨Band.cc_mono a.1 ht.1, ht.2.1, ht.2.2.trans a.2⟩⟩

variable [BackAPI] [AddCommGroup Λ] (hv : V.Good) (hh : H.Good)
include hv hh
variable {g : Sites d Λ}

lemma del {w u p}
    (hp : ∀ A r x, (V.D.del p A w u).map (V.rect r x A w) = V.rect r x A u) :
    ((V.D.extend H.E).del p B w u).map (cone V H g e k B w) = cone V H g e k B u := by
  have eq A r x y :
      ((V.D.extend H.E).del p B w u).map (V.raised r x A B w * H.rect (r+g) y) =
      V.raised r x A B u * H.rect (r+g) y := by
    rwₒ [Drum.del_extend, map_mul_id, Vt.raised, ← map_comp, hv.drum.del_up, map_comp, hp,
      Vt.raised]
  apply eq_of_forall_ge_iff
  intro Y
  rw [((cone_spans hv hh g e k B w).map _).le_iff, (cone_spans hv hh g e k B u).le_iff]
  simp only [eq]

lemma up (h : A ≤ B) (w) :
    ((V.D.extend H.E).up A B w).map (cone V H g e k A w) ≤ cone V H g e k B w := by
  refine ((cone_spans hv hh g e k A w).map _).le ?_
  intro C r x y a valid
  rwₒ [Drum.up_extend, map_mul_id, hv.map_up_raised a h]
  exact (cone_spans hv hh g e k B w).gens C r x y (a.trans h) valid

public theorem sheetwise [DrumAPI] (g : Sites d Λ) (e k) :
    (V.D.extend H.E).Sheetwise (cone V H g e k) where
  le _ _ := cone_le_full hv hh ..
  p _ _ _ h := del hv hh fun A r x => (hv.stable r x A).p h
  q _ _ _ h := del hv hh fun A r x => (hv.stable r x A).q h
  up := up hv hh
  split {ι} _ {B F} s w := by
    refine le_antisymm (Finset.sup_le fun i _ => up hv hh (s.le i) w)
      ((cone_spans hv hh g e k B w).le ?_)
    intro A r x y a valid
    obtain ⟨κ,_,G,u,pieces⟩ := smaller s a
    obtain ⟨_,st⟩ := hv.stitched r x
    rw [Vt.raised, ← (st.splits hv.drum A).split u w]
    refine (((Spans.fin ..).map _).mul _).le ?_
    intro i _
    obtain ⟨j,hj⟩ := pieces i
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
    have atom := (cone_spans hv hh g e k (F j) w).gens (G i) r x y hj (valid.sub (u.le i))
    refine le_trans ?_ (map_mono _ atom)
    rwₒ [Drum.up_extend, map_mul_id, hv.map_up_raised hj (s.le j),
      ← map_comp, hv.drum.up_comp a (u.le i)]
    exact le_rfl

end OAI.NumberTheory.BSD.RADCOM.C14.Duo
