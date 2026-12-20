module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MovieBasic
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost

/-!
# Inheritance of the star property along an axis embedding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP


namespace Dia

variable {C : Sheet} {d d' : Dia C}

/-- Agreement on the domain. -/
structure Agree (d d' : Dia C) : Prop where
  ob {A} : Width A → d.ob A = d'.ob A
  arrow {u : Atom} : u.Valid → ∀ ⦃A⦄, Width A → d.arrow u A = d'.arrow u A

theorem Agree.perm (h : d.Agree d') {A} (hA : Width A) (σ) :
    d.arrow (.perm σ) A = d'.arrow (.perm σ) A :=
  h.arrow (u := .perm σ) trivial hA

theorem Agree.wall (h : d.Agree d') {A p} (hp : Allowed p) (hA : Width A) :
    d.arrow (.wall p) A = d'.arrow (.wall p) A :=
  h.arrow (u := .wall p) hp hA

theorem Agree.valid (h : d.Agree d') (v : d'.Valid) : d.Valid where
  on := fun _ hu _ hA => by rw [h.arrow hu hA,h.ob hA,h.ob (hu.go hA)]; exact v.on hu hA
  one hA := by rw [h.perm hA,h.ob hA]; exact v.one hA
  mul hA σ τ := by rw [h.perm (hA.ren τ),h.perm hA,h.perm hA]; exact v.mul hA σ τ
  act hp _ hA σ := by
    rw [h.perm (hA.add hp.wt),h.wall hp hA,h.perm hA,
      h.wall (hp.ren σ.inj) (hA.ren σ)]
    exact v.act hp hA σ
  comm hp hq _ hA := by
    rw [h.wall hq (hA.add hp.wt),h.wall hp hA,h.wall hp (hA.add hq.wt),h.wall hq hA]
    exact v.comm hp hq hA

theorem Agree.wallRep (h : d.Agree d') (g : Grid) :
    d.wallRep g = d'.wallRep g := by
  apply Rep.ext
  · exact funext fun _ => h.ob (Lane.valid _)
  · funext l l' a
    exact h.arrow (Lane.Edge.valid a) (Lane.valid _)

end Dia

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Movie

variable {C : Sheet} {k : Deck C W P} {x : Movie k E} {S : C.Ob}
  {d : State W P E} {π : Projections W E} {c : ℝ} {e : ℕ ↪ ℕ}

/-- The frame agrees with a state, after injecting axes. -/
structure Inherits (x : Movie k E) (S : C.Ob) (d : State W P E)
    (π : Projections W E) (c : ℝ) (e : ℕ ↪ ℕ) : Prop where
  valid : d.Valid c
  sharp : π.Sharp d
  agree : (x.frame S).toDia.Agree (d.toDia.rename e)
  view {A v} : Width A → Row v → ∀ B w g b,
    x.view A B w v g b S = π (A.ren e) B w (v.renR e) g b

namespace Inherits
variable (h : x.Inherits S d π c e)
include h

theorem dia : (x.frame S).toDia.Valid :=
  h.agree.valid (h.valid.dia.rename e)


theorem equiv (σ : FPerm) {A v} (hA : Width A) (hv : Row v) (B w g b) :
    let k := (W.gv P (.slot B w)).arr ((x.frame S).perm σ A)
    k ⊚ x.view A B w v g b S =
      x.view (A.ren σ) B w (v.renR σ) g b S ⊚ k := by
  have eq : (x.frame S).perm σ A = d.perm (σ.push e) (A.ren e) := h.agree.perm hA σ
  have sq := h.sharp.equiv (σ.push e) (hA.ren e) (hv.ren e.injective) B w g b
  have f : (σ.push e) ∘ e = (e : ℕ → ℕ) ∘ σ := funext (σ.push_apply e)
  rw [HMat.ren_ren,QMat.renR_renR,f] at sq
  rw [eq,h.view hA hv,h.view (hA.ren σ) (hv.ren σ.inj),HMat.ren_ren,QMat.renR_renR]
  exact sq

theorem respects (σ) : (x.frame S).Respects σ where
  on hA := h.dia.on (u := .perm σ) trivial hA
  wall hp hA := h.dia.act hp hA σ
  cut hA hv B w g b := by
    change Arr.map _ (x.view _ B w _ g b S).im ≤ _
    rw [← Arr.im_comp,h.equiv σ hA hv]
    exact Arr.im_comp_le_im ..

theorem window_iso (s : Finset ℕ) :
    (∃ i, (d.window s).Iso s (x.window S s) i) ∧
    (x.projections S s).Correct (x.window S s) s := by
  obtain ⟨σ,ext⟩ := FPerm.extends_inj s e.injective
  let D := WallDom.rat s
  let f A := d.perm σ (offset s A)
  have iso {A} (ha : D.Valid A) : (f A).Iso := h.valid.dia.iso_perm (offset_width ha) _
  have on {A} (ha : D.Valid A) :
      f A :ₒ (d.window s).X A ⟶ (x.window S s).X A := by
    have m := (h.valid.respects (Set.mem_univ σ)).on (offset_width ha)
    rw [(offset_on ha).ren_congr ext] at m
    change f A :ₒ _ ⟶ (x.frame S).ob (offset s A)
    rw [h.agree.ob (offset_width ha)]
    exact m
  have wall {A} {p : Wall ℤ} (ha : D.Valid A) (hp : D.Step p) :
      f (A + p.wt) ⊚ (d.window s).d p A = (x.window S s).d p A ⊚ f A := by
    have allow := allowed_of_step hp
    have a := offset_width ha
    have eq := h.valid.dia.equiv (u := Atom.wall p) allow hp.1.1 a ext
    rw [(offset_on ha).ren_congr ext] at eq
    change d.perm σ (offset s (A + p.wt)) ⊚ _ =
      (x.frame S).arrow (.wall p) (offset s A) ⊚ _
    rw [offset_add,h.agree.wall allow a]
    exact eq
  have old := h.sharp.correct s
  have conj {A v} (ha : D.Valid A) (hv : PacketRow s v) (B w g b) :
      let l := (W.gv P (.slot B w)).arr (f A)
      Arr.Conj l l (π.window s A B w v g b) (x.projections S s A B w v g b) := by
    let G := W.gv P (.slot B w)
    have a := G.arr_on (on ha)
    have i := G.iso_arrT (iso ha)
    refine .of_eq ?_ ((old.proj ha hv B w g b).tgt.trans a.src.symm)
      (a.tgt.trans ((x.projections_nat ha hv B w g b).on S).src.symm) i i
    have eq := h.sharp.equiv σ (offset_width ha) ⟨_,hv⟩ B w g b
    rw [(offset_on ha).ren_congr ext,hv.cols.renR_congr ext,
      ← h.view (offset_width ha) ⟨_,hv⟩] at eq
    exact eq
  have cut {A v} (ha : D.Valid A) (hv : PacketRow s v) (B w g b) :=
    (old.proj ha hv B w g b).im ▸ (conj ha hv B w g b).im
  refine ⟨⟨f,⟨⟨on,wall⟩,iso⟩,cut⟩, ⟨?_,?_⟩⟩
  · intro A v ha hv B w g b
    refine ⟨⟨(x.projections_nat ha hv B w g b).on S,?_⟩,rfl⟩
    have hv' : Row v := ⟨_,hv⟩
    change x.view (offset s A) B w v g b S ⊚ x.view (offset s A) B w v g b S =
      x.view (offset s A) B w v g b S
    rw [h.view (offset_width ha) hv']
    exact (h.sharp.proj ((offset_width ha).ren _) (hv'.ren e.injective) ..).idem
  · intro A v ha hv B w g b
    rw [← (conj ha hv B w g b).ker,old.ker ha hv]
    exact cut ha hv ..

theorem star [C.Length] [PacketRF.Transport] {M : Meter W} {cash : Cash E M.Q}
    (eq : S.rk = c) (money : d.cash M = c • cash) :
    x.Star M cash S := by
  subst c
  choose f i using fun s => (h.window_iso s).1
  refine ⟨{
    nonneg := S.rk_nonneg
    basic s := (h.valid.basic s).iso (x.typed S s) (i s)
    triangle s := (i s).wall.triangle (x.typed S s).wall (h.valid.triangle s)
    respects := fun _ => h.respects _
    one := h.dia.one
    mul ha _ _ _ _ := h.dia.mul ha _ _
  }, fun s => (h.window_iso s).2, ?_, h.equiv⟩
  rw [← money]
  funext j
  cases j with
  | dummy => rfl
  | price s r v => exact (h.valid.basic s).price_iso (x.typed S s) (i s) v
  | pp t =>
    obtain ⟨_,m,u⟩ := h.valid.dia.rename_iso (g := M.g) e
    rw [← h.agree.wallRep] at m
    have j := hom_both (W.ract P) h.valid.dia.on.wallRep h.dia.on.wallRep
      M.valid M.valid m M.valid.id
    exact (j.cost_eq (h.valid.play M) (x.play_valid M S)
      (fun _ => (W.ract P).iso_star (u _) (Ob.iso_id _)) t).symm

end Inherits
end Movie
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
