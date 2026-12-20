module

public import OAI.NumberTheory.BSD.C09.Mask.Rule
public import OAI.NumberTheory.BSD.C09.Vol.VolumeAPI
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
import OAI.NumberTheory.BSD.C09.Vol.SectionOps
import OAI.NumberTheory.BSD.C08.Diag.Approx
import OAI.NumberTheory.BSD.C09.Width.Cells
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Early slots as silk kernels

Take a simultaneous very early translate as an independent second copy.
The representation of the diagonal as the meet of all rectangles holds
because finite submeets have lengths invariant under translation by core.
Deletion follows by simultaneous ordinary slots on merged disjoint profiles.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj Filter Topology

variable {A B C : AC} [A.Tensor] [B.Tensor] [C.Tensor] {G : PhaseGroup}
  {p : Path A B C} {T : Kernel A G} {S : Kernel C G}

def early (G : PhaseGroup) (i : Index) : Z G := Z.e (- (i.1 : ℝ))

lemma early_t : Tendsto (fun i => (early G i).t) net atBot := by
  simp only [early,Z.t_e]
  exact tendsto_neg_atBot_iff.mpr (tendsto_natCast_atTop_atTop.comp tendsto_fst)

/-- A second copy obtained by early translation. -/
structure Echo (f : Frame p T S) where
  K (w : ℝ) (k : Profile G) : (S.tape w).Cut
  clear (w k) : (S.tape w).Clear (K w k)
  copies (w k) : (f.tape w).Match (fun i => T.K w (k.tr (early G i))) (K w k)

lemma Frame.echo [T.Sound] [SectionAPI] [A.Ambient] (f : Frame p T S) (g : Carries p) :
    Nonempty (Echo f) := by
  have h (w k) := (f.tape w).descend (g.neutral _ fun _ => T.neutral w)
    (fun i => T.K w ((k : Profile G).tr (early G i)))
  have c := T.cost_good
  have n (w k) : (0 : WithBot ℝ) ≤ (f.tape w).mid.deg
      ((f.tape w).pre.fiber.cut (fun i => T.K w ((k : Profile G).tr (early G i)))) := by
    refine (f.tape w).mid_deg_dense (U := fun (k : Profile G) i => T.K w (k.tr (early G i)))
      c.dense_regular ?_ ?_ k
    · intro x y i
      exact (T.dist_K_le w _ _).trans_eq (Profile.dist_tr x y (early G i))
    intro x hx
    refine (f.tape w).mid_deg_nonneg (fun i => T.good_K _ (c.regular_tr hx _)) ?_
    simp only [T.price_K _ (c.regular_tr hx _), c.h_tr hx]
    have t : Tendsto (fun i => (early G i).freq) net (𝓝 0) :=
      Real.tendsto_exp_atBot.comp early_t
    simpa only [zero_mul, neg_zero] using (t.mul_const (T.cost.h x w)).neg
  choose K copies clear using fun w k => h w k (n w k)
  exact ⟨⟨K,clear,copies⟩⟩

structure Twinned (T : Kernel A G) where
  R (w v : ℝ) (z : Z G) : (T.tape w ⊗ᵦ T.tape v).Cut → (T.tape w ⊗ᵦ T.tape v).Cut → Prop
  top (w v z) : R w v z ⊤ ⊤
  inf (w v z) {x y x' y'} : R w v z x y → R w v z x' y' → R w v z (x ⊓ x') (y ⊓ y')
  same (w v z) {x y} : R w v z x y → len x = len y
  cross (w v z F H) :
    R w v z ((T.K w F).cross (T.K v H)) ((T.K w (F.tr z)).cross (T.K v (H.tr z)))

namespace Echo

variable {f : Frame p T S} (e : Echo f)

lemma diag (t : Twinned T) (w v k) :
    S.diag w S v k = ⨅ F, ⨅ H, ⨅ (_ : k.Rect F H), (e.K w F).cross (e.K v H) := by
  apply eq_of_len_eq
  · refine le_iInf fun F => le_iInf fun H => le_iInf fun h => (f.diag w v k).le
      ((e.copies w F).cross (e.copies v H)) fun i => Kernel.diag_le (h.tr (early G i))
  · let J := (F : Profile G) × {H // k.Rect F H}
    have := ((f.tape w).tens (f.tape v)).sync_len
      (fun i => t.R w v (early G i))
      (fun _ => t.top ..) (fun _ => t.inf w v _) (fun _ => t.same w v _)
      (f := fun j : J => (S.K w j.1).cross (S.K v j.2))
      (g := fun j : J => (e.K w j.1).cross (e.K v j.2))
      (fun j => ⟨_, _, (f.K w _).cross (f.K v _), (e.copies w _).cross (e.copies v _),
        fun _ => t.cross ..⟩)
    simp only [J, iInf_sigma, iInf_subtype] at this
    exact this

variable {ι : Type} [Fintype ι]

private lemma early_mass (q r : Profile G) :
    ∀ᶠ i in net, (q ⊔ r.tr (early G i)).mass = q.mass + r.mass := by
  obtain ⟨b,h⟩ := q.disjoint_tr_early r
  filter_upwards [early_t.eventually (eventually_le_atBot b)] with i hi
  have h0 : q ⊓ r.tr (early G i) = 0 := (h _ hi).eq_bot
  simpa [h0] using q.mass_sup_add_mass_inf (r.tr (early G i))

lemma volume (l : Layout f) (P : PGraph G ι) (k) :
    T.volume P k = S.volume P k :=
  tendsto_nhds_unique tendsto_const_nhds ((l.table (P.width k)).sec P).len

variable [A.Ambient] [T.Sound] [SectionAPI]

lemma add {k F H : Profile G} (h : k.Rect F H) (w v U V) :
    S.diag w S v k ⊓ (e.K w U ⊗ₛ e.K v V) ≤ (e.K w (U+F)).cross (e.K v (V+H)) := by
  refine ((f.diag ..).inf ((e.copies ..).tens (e.copies ..))).le
    ((e.copies ..).cross (e.copies ..)) fun i => ?_
  rw [Profile.tr_add, Profile.tr_add, Cut.tens_eq_inf]
  exact ((Arena.single T w).pair (Arena.single T v)).diag_inc
    (show Sum.inl () ≠ Sum.inr () by nofun) (h.tr (early G i)) _ _

variable [ArenaAPI] [VolumeAPI]

private lemma early_delete (a : Arena T ι) (P : PGraph G ι) (q r : ι → Profile G)
    (hP : P.Regular T.cost)
    (hq : ∀ j, T.cost.Regular (q j)) (hr : ∀ j, T.cost.Regular (r j)) :
    ∀ᶠ i in net, len (a.opp P q ⊓ a.slots (fun j => (r j).tr (early G i))) =
      T.volume P (fun j => P.eff a.w j - (q j).mass - (r j).mass) := by
  filter_upwards [eventually_all.mpr (fun j => early_mass (q j) (r j))] with i hi
  have c := T.cost_good
  let s j := q j ⊔ (r j).tr (early G i)
  have hs (j) : T.cost.Regular (s j) :=
    c.regular_sup (hq j) (c.regular_tr (hr j) _)
  have h := a.len_opp hP hs
  simp only [Arena.opp, Arena.slots, Arena.K, s, T.K_sup, a.cyl_inf, iInf_inf_eq,
    ← inf_assoc, hi, sub_add_eq_sub_sub] at h
  exact h

lemma delete (l : Layout f) (b : Arena S ι) (P : PGraph G ι) (q r : ι → Profile G)
    (hP : P.Regular S.cost)
    (hq : ∀ j, S.cost.Regular (q j)) (hr : ∀ j, S.cost.Regular (r j)) :
    len (b.opp P q ⊓ ⨅ j, b.cyl j (e.K (b.w j) (r j))) =
      S.volume P (fun j => P.eff b.w j - (q j).mass - (r j).mass) := by
  rw [← f.cost] at hP hq hr
  have h := early_delete (Arena.std T b.w) P q r hP hq hr
  let g := b.iso (Arena.std S b.w) rfl
  rw [← g.e.fiber.len_cut, InfHomClass.map_inf, map_iInf, g.map_opp, ← volume l]
  simp only [show ∀ j, _ from fun j => g.map_cyl j (fun w => e.K w (r j))]
  have m := (l.pair b.w).finite_inf
    (f := fun i j => (Arena.std T b.w).K j ((r j).tr (early G i)))
    (g := fun j => (Arena.std S b.w).cyl j (e.K _ (r j)))
    (fun j => l.cyl _ _ (e.copies ..))
  exact tendsto_nhds_unique ((((l.table b.w).opp q P).inf m).len.congr' h) tendsto_const_nhds

end Echo

lemma Frame.silks [A.Ambient] [T.Sound] [SectionAPI] [ArenaAPI] [VolumeAPI]
    (f : Frame p T S) (l : Layout f) (g : Carries p) (t : Twinned T) :
    Nonempty (Silks S) := by
  obtain ⟨e⟩ := f.echo g
  exact ⟨{
    K' := e.K
    clear := e.clear
    len_K' w k := tendsto_nhds_unique
      (by simpa only [T.rank_K,Profile.mass_tr] using (e.copies w k).len) tendsto_const_nhds
    K'_zero w := (e.copies ..).eq (f.tape w).top fun i => by simp [T.K_zero]
    K'_sup w _ _ := (e.copies ..).eq ((e.copies ..).inf (e.copies ..))
      fun i => by rw [Profile.tr_sup,T.K_sup]
    diag w v k _ := e.diag t w v k
    add _ := e.add
    delete := e.delete l
  }⟩

end OAI.NumberTheory.BSD.C09.Mask
