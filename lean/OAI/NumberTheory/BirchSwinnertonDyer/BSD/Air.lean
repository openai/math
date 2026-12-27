module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.DisplayEta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ZoneDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LampEta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Advection

An action by saturated operators in each word, acting as scalars in
η-coordinates, commutes with displayed operators (of nonnegative fee)
on bright slots. Consequently it commutes with the evaluation of a
single-key admissible operation (of nonnegative fee).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat
open _root_.CategoryTheory CategoryTheory

lemma Separates.cancel_sq {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C]
    {F G H : T ⥤ C} {d a e : T} {ι : Type*}
    {η : ι → Sat G H a} (h : Separates η)
    {f : Sat F F d} {g : Sat G G d} {k : Sat H H d}
    {u : Sat F G e}
    (h₁ : ∀ i, Sq f k (u.comp (η i)) (u.comp (η i)))
    (h₂ : ∀ i, Sq g k (η i) (η i)) :
    Sq f g u u := by
  apply h.ext
  intro i
  rw [relax_comp_left,assoc,assoc u, (h₁ i).eq,assoc, (h₂ i).eq,relax_comp_right]
  rfl

end BSD.SharedCat.Sat
namespace BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory P2 P3 Patch SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {ps qs : List (Cut (STw p I))}

lemma Bright.separates_η (hb : S.Bright ps) (x : Wrd I) (k) (hk : (S.basis x).Clears k) :
    Sat.Separates (S.η x ps k hk) := by
  obtain ⟨l,hl⟩ := Patch.Grid.clear (S.basis x)⁻¹
  have hd := (S.net.cost k).2
  have hf := S.fog_cost k
  refine Sat.separates_of_back _ (fun i => ((S.eta x).back l hl i).qslot ps)
    (add_nonneg hd (S.net.cost l).2) (hb _ _ (hf.add (S.fog_cost l))) ?_
  unfold η
  simpa only [Sat.sum_qslot, Sat.comp_qslot, Sat.relax_qslot, Sat.id_qslot]
    using congrArg (Sat.qslot · ps) ((S.eta x).out_back k hk l hl)

structure Air (S : Sense R p I) (d : STw p I) where
  act (w : Wrd I) : Sat (S.X w) (S.X w) d
  sq w k hk i : Sat.Sq (act w) (act 1) ((S.eta w).out k hk i) ((S.eta w).out k hk i)

namespace Air

variable {d e : STw p I} {x y : Wrd I} (F : Air S d)

abbrev flow (w : Wrd I) (ps) := (F.act w).qslot ps

abbrev Glides (f : Sat (S.slot x ps) (S.slot y ps) e) :=
  Sat.Sq (F.flow x ps) (F.flow y ps) f f

lemma glide_η (x : Wrd I) (k) (hk : (S.basis x).Clears k) (i : x.ι) :
    F.Glides (S.η x ps k hk i) := by
  simpa only [Sat.comp_qslot, Sat.relax_qslot]
    using! congrArg (Sat.qslot · ps) (F.sq x k hk i).eq

lemma glide_display {f : Sat (S.slot x ps) (S.slot y ps) e} {M}
    (h : S.Display f M) (hb : S.Bright ps) (he : 0 ≤ e) :
    F.Glides f := by
  obtain ⟨k,hx,hy⟩ : ∃ k, (S.basis x).Clears k ∧ (S.basis y).Clears k := by
    obtain ⟨k,hk⟩ := Patch.Grid.clear (S.basis x)
    obtain ⟨l,hl⟩ := Patch.Grid.clear (S.basis y)
    exact ⟨k ⊔ l,hk.mono le_sup_left, hl.mono le_sup_right⟩
  let N : Matrix y.ι x.ι ℤ := M.map (fun v => (v.val : ℤ))
  have : M = N.map (Int.castRingHom _) := by ext; simp [N]
  rw [this] at h
  refine (hb.separates_η y k hy).cancel_sq ?_ (F.glide_η y k hy)
  intro j
  rw [h.eq hb he hx hy]
  exact ((Sat.Sq.sum (fun i _ => (F.glide_η x k hx i).flip.zsmul (N j i))).relax _).flip

lemma flow_descend (x : Wrd I) (h : S.Restr ps qs) :
    (F.flow x ps).descend (h x) (h x) = F.flow x qs :=
  Sat.descend_qslot ..

lemma glide_descend {f : Sat (S.slot x ps) (S.slot y ps) e}
    (g : F.Glides f) (h : S.Restr ps qs) :
    F.Glides (f.descend (h x) (h y)) := by
  unfold Glides Sat.Sq
  rw [← F.flow_descend x h, ← F.flow_descend y h, ← Sat.descend_comp,
    ← Sat.descend_comp, g.eq, Sat.descend_relax]

variable {f : WOp x y} {r : WZone I}

lemma glide_zone (hf : f.Ready S) (he : 0 ≤ STw.ofTT p f.cost)
    (hr : r.WFAt p) (fits : ∀ k ∈ f.keys, r.Fits k) :
    F.Glides (f.eval S (r.scuts p)) := by
  apply S.detect_steady hf.wfAt hr fits
  intro r' _ hr' g hg h
  rw [Sat.descend_comp _ _ _ (h x),Sat.descend_relax, Sat.descend_comp _ _ _ (h y),
    F.flow_descend x h, F.flow_descend y h, (hf.heard_zone fits).descend h]
  exact (F.glide_display (hg.display hf) (S.bright_zone hr') he).eq

lemma glide_zone_restr (hf : f.Ready S) (he : 0 ≤ STw.ofTT p f.cost)
    (hr : r.WFAt p) (fits : ∀ k ∈ f.keys, r.Fits k) (l : S.Restr (r.scuts p) ps) :
    F.Glides (f.eval S ps) := by
  rw [← (hf.heard_zone fits).descend l]
  exact F.glide_descend (F.glide_zone hf he hr fits) l

lemma glide_single (hf : f.Ready S) (he : 0 ≤ STw.ofTT p f.cost)
    {k : WKey I} (hk : k.WFAt p) (hs : f.Single k) (l : S.Listens ps k) :
    F.Glides (f.eval S ps) := by
  obtain ⟨c,hl⟩ := l
  apply F.glide_zone_restr (r := (k.withPin c).zone) hf he (by simpa)
    (hs.fits ?_) (by simpa)
  rw [← WZone.fits_withPin c]; exact WZone.fits_zone _

end Air
end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
