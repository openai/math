module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Turn
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Map
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom

/-!
# Pushforward of a rotation witness
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

namespace Gear
variable {T : Tower} {C : Sheet} {r : Recipe} [UPTheory] [C.Length] [C.Tensor]
  {u : Ultrafilter ℕ} {g : Gear T C r} {D : Set (HMat ℕ)}
  {F H : Pen T C} {G : Pen T (UP u (fun _ => C))}
  {a : HMat ℕ → ℕ → C.Arr}


namespace Turn

variable {C' : Sheet} [C'.Length] [C'.Tensor]
  [C.Reg]
  (η : C.Map C') [η.Total] [η.PP] [η.Sym] [η.StrictMul] [η.LengthPreserving]

theorem push (h : g.Turn D F H G a) :
    (g.push η).Turn D (F.push η) (H.push η)
      (G.push (UP.map u (fun _ => η))) (fun d n => η.arr (a d n)) := by
  have sw : (g.push η).swing (F.push η).supp (H.push η) =
      fun n => (g.swing F.supp H n).push η := funext fun n => g.push_swing _ _ _ η
  refine ⟨h.swing, h.joint.pushT η, ?_, ?_, ?_⟩
  · intro d hd
    exact (h.cmp hd).mono fun _ hn => hn.push η
  · rw [sw]
    exact ⟨h.fit.mem, fun hd => (h.fit.obj hd).ob _⟩
  · rw [sw]
    refine ((h.iso.pushT (UP.map u (fun _ => η))).of_eqOn ?_ (.refl ..)).congr
      (fun _ hd => UP.map_arr _ (h.fit_arr hd))
    exact ⟨fun hd => (UP.map_ob (fun _ => η) (h.fit.obj hd)).symm,
      fun hd hd' _ => (UP.map_arr (fun _ => η) (h.fit.map hd hd' _)).symm⟩

end Turn
end Gear
end OAI.NumberTheory.BSD.RADCOM.Rot
